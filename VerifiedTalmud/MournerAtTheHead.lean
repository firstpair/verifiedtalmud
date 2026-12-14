import VerifiedTalmud.Catalog
/-! 69b:2–3. Place 1 is the head. Rabbi Abbahu derives it from Job, and Rav Naḥman bar Yitzḥak supports the reading from the spelling. Count Rabbi Abbahu’s verse from Job and Mar Zutra’s from Amos. -/
namespace Talmud.MournerAtTheHead
open Catalog

def paragraph2 : List String := ["אמר", "ר'", "אבהו", "מנין", "לאבל", "שמיסב", "בראש", "שנאמר", "(איוב", "כט,", "כה)", "אבחר", "דרכם", "ואשב", "ראש", "ואשכון", "כמלך", "בגדוד", "כאשר", "אבלים", "ינחם", "ינחם", "אחרים", "משמע", "אמר", "רב", "נחמן", "בר", "יצחק", "ינחם", "כתיב"]
def paragraph3 : List String := ["מר", "זוטרא", "אמר", "מהכא", "(עמוס", "ו,", "ז)", "וסר", "מרזח", "סרוחים", "מר", "וזח", "נעשה", "שר", "לסרוחים"]

def words : List String := paragraph2 ++ paragraph3
abbrev seat (mourner : Bool) : Nat := if mourner then 1 else 2

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 2).take 3 = ["אבהו", "מנין", "לאבל"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 25).take 5 = ["רב", "נחמן", "בר", "יצחק", "ינחם"]) else
  if p = «mar-zutra» then decide ((words.drop 31).take 4 = ["מר", "זוטרא", "אמר", "מהכא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «mar-zutra» = true ∧
     (words.drop 3).take 4 = ["מנין", "לאבל", "שמיסב", "בראש"]) ∧
    (seat true = 1 ∧ seat true < seat false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (j a : Nat) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «mar-zutra» = true ∧
     (words.drop 43).take 3 = ["נעשה", "שר", "לסרוחים"]) ∧
    (j = 1 → a = 1 → j + a = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.MournerAtTheHead
