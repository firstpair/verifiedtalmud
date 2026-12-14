import VerifiedTalmud.Catalog
/-! 7a:8–9. The first flag marks following Rabbi Yehoshua ben Korḥa, the second a hint. Rabbi Yoḥanan rules with him, so the hint is permitted. The first flag marks a strict first ruling, the second seeking a lenient second one. That combination is forbidden. -/
namespace Talmud.WillYouJoinMeThisEvening
open Catalog

def paragraph8 : List String := ["ת\"ר", "לא", "יאמר", "אדם", "לחבירו", "הנראה", "שתעמוד", "עמי", "לערב", "רבי", "יהושע", "בן", "קרחה", "אומר", "אומר", "אדם", "לחבירו", "הנראה", "שתעמוד", "עמי", "לערב", "אמר", "רבה", "בר", "בר", "חנה", "א\"ר", "יוחנן", "הלכתא", "כרבי", "יהושע", "בן", "קרחה"]
def paragraph9 : List String := ["ת\"ר", "הנשאל", "לחכם", "וטימא", "לא", "ישאל", "לחכם", "ויטהר", "לחכם", "ואסר", "לא", "ישאל", "לחכם", "ויתיר"]

def words : List String := paragraph8 ++ paragraph9
abbrev permitted (followKorha hint : Bool) : Bool := !hint || followKorha
abbrev mayAskAgain (ruledStrict seekLenient : Bool) : Bool := !(ruledStrict && seekLenient)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-korha» then decide ((words.drop 9).take 5 = ["רבי", "יהושע", "בן", "קרחה", "אומר"]) else
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 21).take 5 = ["אמר", "רבה", "בר", "בר", "חנה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 26).take 3 = ["א\"ר", "יוחנן", "הלכתא"]) else
  false

theorem textualCase (f h : Bool) :
    (inPassage «rabbi-yehoshua-b-korha» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 14).take 7 = ["אומר", "אדם", "לחבירו", "הנראה", "שתעמוד", "עמי", "לערב"]) ∧
    (permitted true h = true ∧ permitted f true = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases h <;> decide

theorem consequence (r s : Bool) :
    (inPassage «rabbi-yehoshua-b-korha» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 34).take 7 = ["הנשאל", "לחכם", "וטימא", "לא", "ישאל", "לחכם", "ויטהר"]) ∧
    (mayAskAgain true true = false ∧ mayAskAgain false s = true ∧ mayAskAgain r false = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases s <;> decide

end Talmud.WillYouJoinMeThisEvening
