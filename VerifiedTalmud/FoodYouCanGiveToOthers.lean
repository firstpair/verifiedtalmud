import VerifiedTalmud.Catalog
/-! 101b:2–3. The first flag marks food from which benefit is permitted, the second food that once had a time of fitness. Meat cooked in milk had such a time, so it is susceptible; the others had neither. Food that one may give to others is called food, whatever its history. Rav Asi quoting Rabbi Yoḥanan is identified with Rabbi Assi, his student. -/
namespace Talmud.FoodYouCanGiveToOthers
open Catalog

def paragraph2 : List String := ["ר'", "שמעון", "אומר", "כולן", "אין", "מטמאין", "טומאת", "אוכלין", "ומודה", "ר'", "שמעון", "בבשר", "בחלב", "שמטמא", "טומאת", "אוכלין", "הואיל", "והיתה", "לו", "שעת", "הכושר"]
def paragraph3 : List String := ["ואמר", "רב", "אסי", "אמר", "ר'", "יוחנן", "מאי", "טעמא", "דר'", "שמעון", "(ויקרא", "יא,", "לד)", "מכל", "האוכל", "אשר", "יאכל", "אוכל", "שאתה", "יכול", "להאכילו", "לאחרים", "קרוי", "אוכל", "אוכל", "שאי", "אתה", "יכול", "להאכילו", "לאחרים", "אינו", "קרוי", "אוכל"]

def words : List String := paragraph2 ++ paragraph3
abbrev susceptible (benefitAllowed hadFitTime : Bool) := benefitAllowed || hadFitTime

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 0).take 4 = ["ר'", "שמעון", "אומר", "כולן"]) else
  if p = «rabbi-assi» then decide ((words.drop 21).take 4 = ["ואמר", "רב", "אסי", "אמר"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 23).take 4 = ["אסי", "אמר", "ר'", "יוחנן"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 8).take 8 = ["ומודה", "ר'", "שמעון", "בבשר", "בחלב", "שמטמא", "טומאת", "אוכלין"]) ∧
    (susceptible b true = true ∧ susceptible false false = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (f : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 38).take 7 = ["אוכל", "שאתה", "יכול", "להאכילו", "לאחרים", "קרוי", "אוכל"]) ∧
    (susceptible true f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.FoodYouCanGiveToOthers
