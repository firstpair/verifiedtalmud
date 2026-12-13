import VerifiedTalmud.Catalog
/-! 30a:11. Rabbah bar bar Ḥana describes two collections for Rabbi Yoḥanan. Both give one thousand pieces of fruit despite the tenfold difference in party size. For groups of 100 and 10 respectively, equality of totals forces the smaller party to gather ten times as much per person. If the larger party gathers at least ten each, the smaller must gather at least one hundred each. -/
namespace Talmud.YohananAndTheTwoGinosarCollections
open Catalog

def words : List String := ["והאמר", "רבה", "בר", "בר", "חנה", "כי", "הוה", "אזילנא", "בתריה", "דרבי", "יוחנן", "למיכל", "פירי", "דגינוסר", "כי", "הוינן", "בי", "מאה", "הוה", "מנקטינן", "לכל", "חד", "וחד", "עשרה", "עשרה", "כי", "הוינן", "בי", "עשרה", "הוה", "מנקטינן", "לכל", "חד", "וחד", "מאה", "מאה", "וכל", "מאה", "מינייהו", "(לא)", "הוי", "מחזיק", "להו", "צנא", "בת", "תלתא", "סאוי", "והוה", "אכיל", "להו", "לכולהון", "ואמר", "שבועתא", "דלא", "טעים", "לי", "זיונא", "אימא", "מזונא"]

def total (group share : Nat) := group * share

def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 1).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 9).take 2 = ["דרבי", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 14).take 11 = ["כי", "הוינן", "בי", "מאה", "הוה", "מנקטינן", "לכל", "חד", "וחד", "עשרה", "עשרה"] ∧
     (words.drop 25).take 11 = ["כי", "הוינן", "בי", "עשרה", "הוה", "מנקטינן", "לכל", "חד", "וחד", "מאה", "מאה"]) ∧
    (total 100 10 = 1000 ∧ total 10 100 = total 100 10) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Nat) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 20).take 5 = ["לכל", "חד", "וחד", "עשרה", "עשרה"] ∧
     (words.drop 31).take 5 = ["לכל", "חד", "וחד", "מאה", "מאה"] ∧
     (words.drop 47).take 4 = ["והוה", "אכיל", "להו", "לכולהון"]) ∧
    ((total 100 a = total 10 b ↔ b = 10*a) ∧ (total 100 a = total 10 b → 10 ≤ a → 100 ≤ b)) := by
  refine ⟨by decide, ?_⟩
  unfold total
  omega

end Talmud.YohananAndTheTwoGinosarCollections
