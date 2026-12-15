import VerifiedTalmud.Catalog
/-! 60a:10–11. The flag marks that the passage was written by the initials of its words in alphabetical cues. Reish Lakish, citing Rabbi Yannai, says so, which saves the rule that a passage may not be written by itself. The flags mark that he copies like the tablet (by its cues, from a scroll) and that the tablet had the full text. Reading “like what is written” suffices; the full text is not needed. -/
namespace Talmud.SotaPassageInInitialsOnTheTablet
open Catalog

def paragraph10 : List String := ["איתיביה", "אף", "היא", "עשתה", "טבלא", "של", "זהב", "שפרשת", "סוטה", "כתובה", "עליה", "א\"ר", "שמעון", "בן", "לקיש", "משום", "ר'", "ינאי", "באל\"ף", "בי\"ת"]
def paragraph11 : List String := ["איתיביה", "כשהוא", "כותב", "רואה", "וכותב", "מה", "שכתוב", "בטבלא", "אימא", "כמה", "שכתוב", "בטבלא"]

def words : List String := paragraph10 ++ paragraph11
abbrev initialsOnly (p : Person) (alephBet : Bool) : Bool := decide (p = «rabbi-shimon-b-lakish») && alephBet
abbrev citedFrom (inTheNameOf : Bool) : Person := if inTheNameOf then «rabbi-yannai» else «rabbi-shimon-b-lakish»
abbrev copiedAs (likeTablet fullText : Bool) : Bool := likeTablet || fullText

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 12).take 3 = ["שמעון", "בן", "לקיש"]) else
  if p = «rabbi-yannai» then decide ((words.drop 17).take 1 = ["ינאי"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 11).take 9 = ["א\"ר", "שמעון", "בן", "לקיש", "משום", "ר'", "ינאי", "באל\"ף", "בי\"ת"]) ∧
    ((initialsOnly «rabbi-shimon-b-lakish» a = true ↔ a = true) ∧ citedFrom true = «rabbi-yannai») := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (l f : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 28).take 4 = ["אימא", "כמה", "שכתוב", "בטבלא"]) ∧
    (copiedAs l f = true ↔ l = true ∨ f = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases f <;> decide

end Talmud.SotaPassageInInitialsOnTheTablet
