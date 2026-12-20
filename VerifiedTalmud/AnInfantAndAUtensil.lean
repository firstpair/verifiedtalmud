import VerifiedTalmud.Catalog
/-! 5a:16, 5a:20–21. A monetary assessment is possible even though no fixed rate applies. Distinguish an explicit assessment from Rabbi Meir’s interpretation of an otherwise ineffective fixed vow. Rav Giddel’s report in Rav’s name is aligned with Rabbi Meir. A mistake about an infant’s rate may be plausible and one about a utensil implausible. The answer still distinguishes the two approaches even for a utensil. -/
namespace Talmud.AnInfantAndAUtensil
open Catalog

def paragraph16 : List String := ["מתני׳", "פחות", "מבן", "חדש", "נידר", "אבל", "לא", "נערך:"]
def paragraph20 : List String := ["מהו", "דתימא", "אפילו", "כרבנן", "התם", "הוא", "דטעי", "סבר", "כי", "היכי", "דאיכא", "ערכין", "לבן", "חודש", "איכא", "נמי", "לפחות", "מבן", "חודש"]
def paragraph21 : List String := ["אבל", "הכא", "דליכא", "למיטעי", "ודאי", "אדם", "יודע", "שאין", "ערך", "לכלי", "וגמר", "ואמר", "לשם", "דמים", "קמשמע", "לן"]
def context5ap17 : List String := ["גמ׳", "ת\"ר", "המעריך", "פחות", "מבן", "חדש", "ר\"מ", "אומר", "נותן", "דמיו", "וחכמים", "אומרים", "לא", "אמר", "כלום"]
def context5ap19 : List String := ["כמאן", "אזלא", "הא", "דאמר", "רב", "גידל", "א\"ר", "האומר", "ערך", "כלי", "עלי", "נותן", "דמים", "כר\"מ", "פשיטא", "דכר\"מ", "אתיא"]
def words : List String := paragraph16 ++ paragraph20 ++ paragraph21

def obligation (explicitAssessment reinterpret fixedValue : Bool) :=
  explicitAssessment || fixedValue || reinterpret
def converted (meir _mistakePlausible : Bool) := obligation false meir false

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((context5ap17.drop 6).take 4 = ["ר\"מ", "אומר", "נותן", "דמיו"]) else
  if p = «rav-giddel» then decide ((context5ap19.drop 4).take 2 = ["רב", "גידל"]) else
  if p = «rav» then decide ((context5ap19.drop 6).take 5 = ["א\"ר", "האומר", "ערך", "כלי", "עלי"]) else
  false

theorem infant (convert : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 1).take 7 = ["פחות", "מבן", "חדש", "נידר", "אבל", "לא", "נערך:"]) ∧
    (obligation true convert false = true ∧ obligation false convert false = convert) := by
  refine ⟨by decide, ?_⟩
  cases convert <;> decide

theorem ambiguity (meir : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rav-giddel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 12).take 3 = ["התם", "הוא", "דטעי"] ∧
     (words.drop 27).take 4 = ["אבל", "הכא", "דליכא", "למיטעי"] ∧
     (words.drop 39).take 4 = ["לשם", "דמים", "קמשמע", "לן"]) ∧
    (converted meir false = converted meir true ∧ converted true false ≠ converted false false) := by
  refine ⟨by decide, ?_⟩
  cases meir <;> decide

end Talmud.AnInfantAndAUtensil
