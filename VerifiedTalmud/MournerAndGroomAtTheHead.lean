import VerifiedTalmud.Catalog
/-! 28b:24–27. The flags say the person is a mourner and that he is a groom. Rabbi Abbahu derives from Job that the mourner sits at the head; Rav Naḥman bar Yitzḥak reads the verse as written, and Mar Zutra brings another verse. Rabbi Ḥama bar Ḥanina derives from “as a groom adorned like a priest” that the groom too sits at the head; one who is neither does not. -/
namespace Talmud.MournerAndGroomAtTheHead
open Catalog

def paragraph24 : List String := ["א\"ר", "אבהו", "מנין", "לאבל", "שמיסב", "בראש", "שנאמר", "(איוב", "כט,", "כה)", "אבחר", "דרכם", "ואשב", "ראש", "ואשכון", "כמלך", "בגדוד", "כאשר", "אבלים", "ינחם"]
def paragraph25 : List String := ["ינחם", "אחריני", "משמע", "אמר", "רב", "נחמן", "בר", "יצחק", "ינחם", "כתיב"]
def paragraph26 : List String := ["מר", "זוטרא", "אמר", "מהכא", "(עמוס", "ו,", "ז)", "וסר", "מרזח", "סרוחים", "מרזח", "נעשה", "שר", "לסרוחים"]
def paragraph27 : List String := ["אמר", "ר'", "חמא", "בר", "חנינא", "מנין", "לחתן", "שמיסב", "בראש", "שנאמר", "(ישעיהו", "סא,", "י)", "כחתן", "יכהן", "פאר", "מה", "כהן", "בראש", "אף", "חתן", "בראש"]

def words : List String := paragraph24 ++ paragraph25 ++ paragraph26 ++ paragraph27
abbrev sitsAtHead (mourner groom : Bool) : Bool := mourner || groom

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 1).take 2 = ["אבהו", "מנין"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 24).take 4 = ["רב", "נחמן", "בר", "יצחק"]) else
  if p = «mar-zutra» then decide ((words.drop 30).take 2 = ["מר", "זוטרא"]) else
  if p = «rabbi-hama-b-r-hanina» then decide ((words.drop 46).take 3 = ["חמא", "בר", "חנינא"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «mar-zutra» = true ∧
     inPassage «rabbi-hama-b-r-hanina» = true ∧
     (words.drop 2).take 4 = ["מנין", "לאבל", "שמיסב", "בראש"]) ∧
    (sitsAtHead true g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «mar-zutra» = true ∧
     inPassage «rabbi-hama-b-r-hanina» = true ∧
     (words.drop 49).take 4 = ["מנין", "לחתן", "שמיסב", "בראש"]) ∧
    (sitsAtHead m true = true ∧ sitsAtHead false false = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.MournerAndGroomAtTheHead
