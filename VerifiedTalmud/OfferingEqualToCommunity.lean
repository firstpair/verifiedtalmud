import VerifiedTalmud.Catalog
/-! 9b:3–4. The flags record equality with the community in the Yom Kippur atonement and in the commandments of the whole year, the two measures the discussion uses. Set the first flag false as the objection does for priests. -/
namespace Talmud.OfferingEqualToCommunity
open Catalog

def paragraph3 : List String := ["אלא", "שאין", "כ\"ג", "חייב", "כו':", "אמר", "חזקיה", "מ\"ט", "דר\"ש", "דכתיב", "(במדבר", "יט,", "כ)", "ונכרתה", "הנפש", "ההיא", "מתוך", "הקהל", "מי", "שקרבנו", "שוה", "לקהל", "יצא", "זה", "שאין", "קרבנו", "שוה", "לקהל"]
def paragraph4 : List String := ["א\"כ", "נשיא", "נמי", "אין", "קרבנו", "שוה", "לקהל", "שוה", "בכפרה", "דיוה\"כ", "א\"כ", "כהנים", "נמי", "לא", "שוו", "לקהל", "בכפרה", "דיוה\"כ", "כהנים", "שוו", "לקהל", "בשאר", "מצות", "דשנה", "כולה"]

def words : List String := paragraph3 ++ paragraph4
abbrev included (yomKippur yearRound : Bool) := yomKippur || yearRound

def inPassage (p : Person) : Bool :=
  if p = «hizkiyah-b-hiyya» then decide ((words.drop 6).take 1 = ["חזקיה"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     (words.drop 18).take 10 = ["מי", "שקרבנו", "שוה", "לקהל", "יצא", "זה", "שאין", "קרבנו", "שוה", "לקהל"]) ∧
    (included a b = false ↔ a = false ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (y : Bool) :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     (words.drop 46).take 7 = ["כהנים", "שוו", "לקהל", "בשאר", "מצות", "דשנה", "כולה"]) ∧
    (included false y = true ↔ y = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.OfferingEqualToCommunity
