import ReviewSpec
import Fuglede
#print ReviewSpec.InputOutput
#print ReviewSpec.Even
#check (@Independent.two_odd_primes : ReviewSpec.Even)

#print ReviewSpec.Balanced
#print ReviewSpec.MatrixInput
#check (@Independent.three_prime_fourier : ReviewSpec.Balanced)
#check (@Independent.three_prime_unitary : ReviewSpec.MatrixInput)

#print ReviewSpec.AllSizes
#print ReviewSpec.EvenAllSizes
#check (@Independent.binary_all_unitary : ReviewSpec.EvenAllSizes)

#print ReviewSpec.DivisorSizes
#check (@Independent.three_prime_dvd_unitary : ReviewSpec.DivisorSizes)
