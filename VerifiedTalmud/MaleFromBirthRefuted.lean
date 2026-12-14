import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 127a:3–4. A true flag marks a child recognizably male from the moment of birth. The baraita has the mother of a child of unclear sex observe the periods for both a male and a female. A true flag marks that she observes them. -/
namespace Talmud.MaleFromBirthRefuted
open Catalog

def paragraph3 : List String := ["רב", "שרביא", "אמר", "אף", "אין", "אמו", "טמאה", "לידה", "דאמר", "קרא", "אשה", "כי", "תזריע", "וילדה", "זכר", "וטמאה", "שבעת", "ימים", "עד", "שיהא", "זכר", "משעת", "לידה"]
def paragraph4 : List String := ["מיתיבי", "המפלת", "טומטום", "ואנדרוגינוס", "תשב", "לזכר", "ולנקיבה", "תיובתי'", "דרב", "שרביא", "תיובתא"]

def words : List String := paragraph3 ++ paragraph4
abbrev birthImpurity (maleFromBirth : Bool) := maleFromBirth
abbrev refuted (motherObserves : Bool) := motherObserves

def inPassage (p : Person) : Bool :=
  if p = «rav-sherevya» then decide ((words.drop 0).take 3 = ["רב", "שרביא", "אמר"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rav-sherevya» = true ∧
     (words.drop 3).take 5 = ["אף", "אין", "אמו", "טמאה", "לידה"] ∧
     (words.drop 18).take 5 = ["עד", "שיהא", "זכר", "משעת", "לידה"]) ∧
    (birthImpurity m = false ↔ m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m : Bool) :
    (inPassage «rav-sherevya» = true ∧
     (words.drop 27).take 3 = ["תשב", "לזכר", "ולנקיבה"] ∧
     (words.drop 33).take 1 = ["תיובתא"]) ∧
    (refuted m = true ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.MaleFromBirthRefuted
