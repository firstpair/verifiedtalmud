import VerifiedTalmud.Catalog
/-! 29a:11–12. From Rav’s derivation alone one would apply doubtful impurity in a public domain too; the sota, secluded in private, limits it to the private domain. Flags: private domain, and an entity with awareness to be asked. From the sota alone one would require awareness in both the touching and the touched; Rav’s derivation, quoted by Rav Giddel, shows that in a private domain awareness decides the doubt. -/
namespace Talmud.RavGiddelAndTheSotaDerivation
open Catalog

def paragraph11 : List String := ["ואיצטריך", "דרב", "גידל", "אמר", "רב", "ואיצטריך", "למיגמר", "מסוטה", "דאי", "מדרב", "הוה", "אמינא", "בין", "ברשות", "היחיד", "ובין", "ברשות", "הרבים", "איצטריך", "למיגמר", "מסוטה"]
def paragraph12 : List String := ["ואי", "מסוטה", "הוה", "אמינא", "עד", "דאיכא", "דעת", "נוגע", "ומגיע", "צריכא"]

def words : List String := paragraph11 ++ paragraph12
abbrev impureByDoubt (privateDomain hasAwareness : Bool) := privateDomain && hasAwareness

def inPassage (p : Person) : Bool :=
  if p = «rav-giddel» then decide ((words.drop 1).take 4 = ["דרב", "גידל", "אמר", "רב"]) else
  if p = «rav» then decide ((words.drop 3).take 2 = ["אמר", "רב"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-giddel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 12).take 9 = ["בין", "ברשות", "היחיד", "ובין", "ברשות", "הרבים", "איצטריך", "למיגמר", "מסוטה"]) ∧
    (impureByDoubt false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    (inPassage «rav-giddel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 25).take 5 = ["עד", "דאיכא", "דעת", "נוגע", "ומגיע"]) ∧
    (impureByDoubt true a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.RavGiddelAndTheSotaDerivation
