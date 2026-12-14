import VerifiedTalmud.Catalog
/-! 58a:12–14. The flags record that part of the item goes on the altar fire and that it is called an offering. Levi’s teaching includes the oil under the word offering. Assume, as Rav’s answer requires, that none of it goes on the fire. -/
namespace Talmud.NamedOfferingOrFire
open Catalog

def paragraph12 : List String := ["כתנאי", "ר'", "אליעזר", "אומר", "כל", "שממנו", "לאישים", "רבי", "עקיבא", "אומר", "כל", "ששמו", "קרבן"]
def paragraph13 : List String := ["מאי", "בינייהו", "אמר", "רב", "חסדא", "בשר", "חטאת", "העוף", "איכא", "בינייהו"]
def paragraph14 : List String := ["רב", "אמר", "לוג", "שמן", "של", "מצורע", "איכא", "בינייהו", "דתני", "לוי", "(במדבר", "יח,", "ט)", "כל", "קרבנם", "לרבות", "לוג", "שמן", "של", "מצורע"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev eliezerTest (onFire _named : Bool) := onFire
abbrev akivaTest (_onFire named : Bool) := named

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 2).take 1 = ["אליעזר"]) else
  if p = «rabbi-akiva» then decide ((words.drop 8).take 1 = ["עקיבא"]) else
  if p = «rav-chisda» then decide ((words.drop 17).take 1 = ["חסדא"]) else
  if p = «rav» then decide ((words.drop 23).take 3 = ["רב", "אמר", "לוג"]) else
  if p = «levi-b-sisi» then decide ((words.drop 32).take 1 = ["לוי"]) else
  false

theorem textualCase (f n : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rav» = true ∧
     inPassage «levi-b-sisi» = true ∧
     (words.drop 4).take 3 = ["כל", "שממנו", "לאישים"] ∧
     (words.drop 10).take 3 = ["כל", "ששמו", "קרבן"]) ∧
    (eliezerTest f n ≠ akivaTest f n ↔ f ≠ n) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases n <;> decide

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rav» = true ∧
     inPassage «levi-b-sisi» = true ∧
     (words.drop 25).take 6 = ["לוג", "שמן", "של", "מצורע", "איכא", "בינייהו"] ∧
     (words.drop 36).take 7 = ["כל", "קרבנם", "לרבות", "לוג", "שמן", "של", "מצורע"]) ∧
    (eliezerTest false true = false ∧ akivaTest false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NamedOfferingOrFire
