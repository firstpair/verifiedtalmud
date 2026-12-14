import VerifiedTalmud.Catalog
/-! 11b:12–13. The flags record whether the house is designated to an owner and whether it has a dwelling. The verse “he whose house it is” excludes houses not designated to one owner, unless a dwelling makes it like a house. The flags record whether the ruling follows Rabbi Meir and whether the synagogue has a dwelling for the attendant. All require a mezuza when there is a dwelling; without one Rabbi Meir requires it and the Sages exempt. Rabbi Meir is not linked because he appears only by abbreviation. -/
namespace Talmud.LeprosyAndMezuzaOfSynagogue
open Catalog

def paragraph12 : List String := ["ובית", "הכנסת", "מי", "מטמא", "בנגעים", "והתניא", "יכול", "יהיו", "בתי", "כנסיות", "ובתי", "מדרשות", "מטמאין", "בנגעים", "ת\"ל", "ובא", "אשר", "לו", "הבית", "מי", "שמיוחד", "לו", "יצאו", "אלו", "שאין", "מיוחדין", "לו"]
def paragraph13 : List String := ["לא", "קשיא", "הא", "ר\"מ", "הא", "רבנן", "דתניא", "בית", "הכנסת", "שיש", "בה", "בית", "דירה", "לחזן", "הכנסת", "חייב", "במזוזה", "ושאין", "בה", "בית", "דירה", "ר\"מ", "מחייב", "וחכמים", "פוטרין"]

def words : List String := paragraph12 ++ paragraph13
abbrev leprosyApplies (designatedToOwner hasResidence : Bool) := designatedToOwner || hasResidence
abbrev mezuzaRequired (meirView hasResidence : Bool) := meirView || hasResidence

theorem textualCase (r : Bool) :
    ((words.drop 19).take 8 = ["מי", "שמיוחד", "לו", "יצאו", "אלו", "שאין", "מיוחדין", "לו"]) ∧
    (leprosyApplies false r = r ∧ leprosyApplies true r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (m r : Bool) :
    ((words.drop 44).take 8 = ["ושאין", "בה", "בית", "דירה", "ר\"מ", "מחייב", "וחכמים", "פוטרין"]) ∧
    (mezuzaRequired m r = false ↔ m = false ∧ r = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases r <;> decide

end Talmud.LeprosyAndMezuzaOfSynagogue
