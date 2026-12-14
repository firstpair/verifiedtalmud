import VerifiedTalmud.Catalog
/-! 98b:7–8. Count the attribution to Rabbi Yishmael and the alternative attribution. Multiply the width of four cubits by the length, in square cubits. -/
namespace Talmud.FourBySixCowshed
open Catalog

def paragraph7 : List String := ["ר'", "ישמעאל", "אומר", "רפת", "בקר", "היא", "זו", "הרוצה", "לעשות", "כו':", "רפת", "בקר", "מאן", "קתני", "לה", "איכא", "דאמר", "ר'", "ישמעאל", "קתני", "לה", "ואיכא", "דאמר", "ר\"ע", "קתני", "לה"]
def paragraph8 : List String := ["איכא", "דאמר", "ר\"ע", "קתני", "לה", "וה\"ק", "אע\"פ", "שרפת", "בקר", "היא", "פעמים", "שאדם", "עושה", "דירתו", "כרפת", "בקר", "ואיכא", "דאמר", "ר'", "ישמעאל", "קתני", "לה", "וה\"ק", "שהרוצה", "לעשות", "רפת", "בקר", "עושה", "ארבע", "אמות", "על", "שש:"]

def words : List String := paragraph7 ++ paragraph8


def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 1).take 1 = ["ישמעאל"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 10).take 5 = ["רפת", "בקר", "מאן", "קתני", "לה"]) ∧
    (a = 1 → b = 1 → a + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (l : Nat) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 49).take 8 = ["שהרוצה", "לעשות", "רפת", "בקר", "עושה", "ארבע", "אמות", "על"]) ∧
    (l = 6 → 4 * l = 24) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.FourBySixCowshed
