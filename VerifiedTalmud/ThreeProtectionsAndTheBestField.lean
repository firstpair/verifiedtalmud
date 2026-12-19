import VerifiedTalmud.Catalog
/-! 48b:9–12. For the first three claims test only the protection of property transferred to a buyer. For a finder test the distinct exemption from swearing. Abaye explains Rabbi Yishmael by switching the reference holding from the injured party to the one causing damage. Use increasing scores for quality and compare benchmarks before selecting a parcel. -/
namespace Talmud.ThreeProtectionsAndTheBestField
open Catalog

def paragraph9 : List String := ["אין", "מוציאין", "לאכילת", "פירות", "ולשבח", "קרקעות"]
def paragraph10 : List String := ["ולמזון", "האשה", "והבנות", "מנכסים", "משועבדין", "מפני", "תיקון", "העולם"]
def paragraph11 : List String := ["והמוצא", "מציאה", "לא", "ישבע", "מפני", "תיקון", "העולם:"]
def paragraph12 : List String := ["גמ׳", "מפני", "תיקון", "העולם", "דאורייתא", "היא", "דכתיב", "(שמות", "כב,", "ד)", "מיטב", "שדהו", "ומיטב", "כרמו", "ישלם"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12
def context48bp13 : List String := ["אמר", "אביי", "לא", "צריכא", "אלא", "לרבי", "ישמעאל", "דאמר", "מדאורייתא", "בדניזק", "שיימינן", "קמ\"ל", "מפני", "תיקון", "העולם", "שיימינן", "בדמזיק"]
def context48bp6 : List String := ["מתני׳", "הניזקין", "שמין", "להן", "בעידית", "ובעל", "חוב", "בבינונית", "וכתובת", "אשה", "בזיבורית", "ר\"מ", "אומר", "אף", "כתובת", "אשה", "בבינונית"]
inductive Claim where
  | fruit | improvement | support | found
  deriving DecidableEq
def shield (c : Claim) (purchased : Bool) := c == .found || purchased
def standardOf (enacted : Bool) (victim actor : Nat) := if enacted then actor else victim
def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((context48bp13.drop 0).take 2 = ["אמר", "אביי"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((context48bp13.drop 5).take 2 = ["לרבי", "ישמעאל"]) else
  false

theorem textualCase (c : Claim) :
    ((words.drop 0).take 6 = ["אין", "מוציאין", "לאכילת", "פירות", "ולשבח", "קרקעות"] ∧
     (words.drop 6).take 5 = ["ולמזון", "האשה", "והבנות", "מנכסים", "משועבדין"] ∧
     (words.drop 14).take 4 = ["והמוצא", "מציאה", "לא", "ישבע"]) ∧
    (shield c true = shield c false ↔ c = .found) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (v a : Nat) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 22).take 5 = ["מפני", "תיקון", "העולם", "דאורייתא", "היא"] ∧
     (words.drop 31).take 5 = ["מיטב", "שדהו", "ומיטב", "כרמו", "ישלם"]) ∧
    (((context48bp6.drop 1).take 4 = ["הניזקין", "שמין", "להן", "בעידית"] ∧ (context48bp13.drop 8).take 9 = ["מדאורייתא", "בדניזק", "שיימינן", "קמ\"ל", "מפני", "תיקון", "העולם", "שיימינן", "בדמזיק"]) ∧ (standardOf true v a > standardOf false v a ↔ v < a)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  simp [standardOf]

end Talmud.ThreeProtectionsAndTheBestField
