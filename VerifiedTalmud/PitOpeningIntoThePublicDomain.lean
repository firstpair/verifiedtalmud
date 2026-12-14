import VerifiedTalmud.Catalog
/-! 49b:16–17. The flags record a pit in the public domain, that he renounced his property but not the pit, and Rabbi Akiva’s view. For Rabbi Akiva that pit is the pit of the Torah; Rabbi Yishmael speaks of a pit opening into the public domain. Everyone agrees that he is liable for a pit in the public domain, whether opened or dug. -/
namespace Talmud.PitOpeningIntoThePublicDomain
open Catalog

def paragraph16 : List String := ["גמ׳", "ת\"ר", "החופר", "בור", "ברה\"י", "ופתחו", "לרה\"ר", "(ברה\"ר", "ופתחו", "לרה\"י)", "חייב", "וזהו", "בור", "האמור", "בתורה", "דברי", "ר'", "ישמעאל", "ר\"ע", "אומר", "הפקיר", "רשותו", "ולא", "הפקיר", "בורו", "זהו", "בור", "האמור", "בתורה"]
def paragraph17 : List String := ["אמר", "רבה", "בבור", "ברה\"ר", "כ\"ע", "לא", "פליגי", "דמיחייב", "מ\"ט", "אמר", "קרא", "(שמות", "כא,", "לג)", "כי", "יפתח", "וכי", "יכרה", "אם", "על", "פתיחה", "חייב", "על", "כרייה", "לא", "כל", "שכן", "אלא", "שעל", "עסקי", "פתיחה", "ועל", "עסקי", "כרייה", "באה", "לו", "לא", "נחלקו", "אלא"]

def words : List String := paragraph16 ++ paragraph17
abbrev pitLiable (inPublic renouncedProperty akivaView : Bool) := inPublic || (renouncedProperty && akivaView)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 17).take 1 = ["ישמעאל"]) else
  if p = «rabbi-akiva» then decide ((words.drop 18).take 3 = ["ר\"ע", "אומר", "הפקיר"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 29).take 3 = ["אמר", "רבה", "בבור"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 20).take 5 = ["הפקיר", "רשותו", "ולא", "הפקיר", "בורו"]) ∧
    (pitLiable false true a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 34).take 3 = ["לא", "פליגי", "דמיחייב"]) ∧
    (pitLiable true false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PitOpeningIntoThePublicDomain
