import VerifiedTalmud.Catalog
/-! 15a:21–22. A true flag marks the owner. Rabbi Ḥanina applies the parable to a righteous person lost to his generation. Record the direction of the sighting as the words give it. -/
namespace Talmud.PearlLostToOwner
open Catalog

def paragraph21 : List String := ["ואמר", "ר\"א", "אמר", "רבי", "חנינא", "צדיק", "אבד", "לדורו", "אבד", "משל", "לאדם", "שאבדה", "לו", "מרגלית", "כל", "מקום", "שהיא", "מרגלית", "שמה", "לא", "אבדה", "אלא", "לבעלה"]
def paragraph22 : List String := ["וכל", "זה", "איננו", "שוה", "לי", "אמר", "רבי", "אלעזר", "אמר", "רבי", "חנינא", "בשעה", "שראה", "המן", "את", "מרדכי", "יושב", "בשער", "המלך", "אמר", "כל", "זה", "אינו", "שוה", "לי", "כדרב", "חסדא", "דאמר", "רב", "חסדא", "זה", "בא", "בפרוזבולי", "וזה", "בא"]

def words : List String := paragraph21 ++ paragraph22
abbrev lost (owner : Bool) := owner
abbrev saw (p : Person) : Option Person := if p = «haman» then some «mordekhai» else none

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 28).take 6 = ["אמר", "רבי", "אלעזר", "אמר", "רבי", "חנינא"]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 4).take 1 = ["חנינא"]) else
  if p = «haman» then decide ((words.drop 36).take 1 = ["המן"]) else
  if p = «mordekhai» then decide ((words.drop 38).take 1 = ["מרדכי"]) else
  if p = «rav-chisda» then decide ((words.drop 49).take 1 = ["חסדא"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «haman» = true ∧
     inPassage «mordekhai» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 14).take 9 = ["כל", "מקום", "שהיא", "מרגלית", "שמה", "לא", "אבדה", "אלא", "לבעלה"]) ∧
    (lost a ≠ lost b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «haman» = true ∧
     inPassage «mordekhai» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 34).take 8 = ["בשעה", "שראה", "המן", "את", "מרדכי", "יושב", "בשער", "המלך"]) ∧
    (saw «haman» = some «mordekhai» ∧ saw «mordekhai» = none) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PearlLostToOwner
