import VerifiedTalmud.Catalog
/-! 98a:2–5. The first flag marks wine that soured in the seller’s jugs, the second that the buyer said he wanted it for cooking. Rabbi Yosei son of Rabbi Ḥanina limits the mishna’s exemption to the buyer’s jugs. Rava: otherwise the seller could say “you should not have kept it so long”; only a buyer who wanted the wine for cooking may wait. -/
namespace Talmud.SoursInWhoseJugs
open Catalog

def paragraph2 : List String := ["גמ׳", "אמר", "ר'", "יוסי", "בר'", "חנינא", "לא", "שנו", "אלא", "בקנקנים", "דלוקח", "אבל", "בקנקנים", "דמוכר", "אמר", "ליה", "הא", "חמרך", "והא", "קנקנך"]
def paragraph3 : List String := ["וכי", "קנקנין", "דמוכר", "מאי", "הוי", "לימא", "ליה", "לא", "איבעי", "לך", "לשהויי", "לא", "צריכא", "דאמר", "ליה", "למקפה"]
def paragraph4 : List String := ["ומאי", "דוחקיה", "דר'", "יוסי", "בר'", "חנינא", "לאוקמא", "למתניתין", "בקנקנין", "דלוקח", "ודאמר", "ליה", "למקפה", "לוקמא", "בקנקנין", "דמוכר", "ודלא", "אמר", "ליה", "למקפה"]
def paragraph5 : List String := ["אמר", "רבא", "מתניתין", "קשיתיה", "דקתני", "אם", "ידוע", "שיינו", "מחמיץ", "הרי", "זה", "מקח", "טעות", "אמאי", "לימא", "ליה", "לא", "איבעי", "לך", "לשהויי", "אלא", "לאו", "שמע", "מינה", "דאמר", "ליה", "למקפה", "שמע", "מינה"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5
abbrev sellerLiable (sellersJugs forCooking : Bool) := sellersJugs && forCooking

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 2).take 4 = ["ר'", "יוסי", "בר'", "חנינא"]) else
  if p = «rava» then decide ((words.drop 56).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rava» = true ∧
     (words.drop 11).take 9 = ["אבל", "בקנקנים", "דמוכר", "אמר", "ליה", "הא", "חמרך", "והא", "קנקנך"]) ∧
    (sellerLiable false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rava» = true ∧
     (words.drop 80).take 5 = ["דאמר", "ליה", "למקפה", "שמע", "מינה"]) ∧
    (sellerLiable true c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.SoursInWhoseJugs
