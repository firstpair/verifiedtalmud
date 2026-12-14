import VerifiedTalmud.Catalog
/-! 13a:1–3. Within thirty days the commandment is one course; afterwards he either redeems the firstborn donkey or breaks its neck. Which course the first thirty days require is the point in dispute and is not decided here. Rava assigns one to Rabbi Eliezer, who draws the comparison, and the other to the Rabbis, who do not. -/
namespace Talmud.ThirtyDaysThenTwoCourses
open Catalog

def paragraph1 : List String := ["רב", "ששת", "אמר", "לומר", "שאינו", "עובר", "עליו"]
def paragraph2 : List String := ["מתיב", "רמי", "בר", "חמא", "מצותו", "כל", "שלשים", "יום", "מכאן", "ואילך", "או", "פודהו", "או", "עורפו", "מאי", "לאו", "מצוה", "לשהותו", "כל", "שלשים", "יום", "לא", "מצוה", "לפדותו", "כל", "שלשים", "יום"]
def paragraph3 : List String := ["אי", "הכי", "מכאן", "ואילך", "או", "פודהו", "או", "עובר", "עליו", "מיבעי", "ליה", "אלא", "אמר", "רבא", "לא", "קשיא", "הא", "רבי", "אליעזר", "דמקשי", "הא", "רבנן", "דלא", "מקשי:"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev coursesOpen (day : Nat) : Nat := if day ≤ 30 then 1 else 2
abbrev conflict (sameTanna : Bool) := sameTanna

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 0).take 2 = ["רב", "ששת"]) else
  if p = «rami-b-hama» then decide ((words.drop 8).take 3 = ["רמי", "בר", "חמא"]) else
  if p = «rava» then decide ((words.drop 46).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase  :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rami-b-hama» = true ∧
     inPassage «rava» = true ∧
     (words.drop 11).take 10 = ["מצותו", "כל", "שלשים", "יום", "מכאן", "ואילך", "או", "פודהו", "או", "עורפו"]) ∧
    (coursesOpen 30 = 1 ∧ coursesOpen 31 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rami-b-hama» = true ∧
     inPassage «rava» = true ∧
     (words.drop 50).take 8 = ["הא", "רבי", "אליעזר", "דמקשי", "הא", "רבנן", "דלא", "מקשי:"]) ∧
    (conflict s = false ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ThirtyDaysThenTwoCourses
