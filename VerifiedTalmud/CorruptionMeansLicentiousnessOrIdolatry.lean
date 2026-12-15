import VerifiedTalmud.Catalog
/-! 23b:8. First flag: a blemish disqualifies it; second: it was the object of corruption. Since a blemish disqualifies it, licentiousness and idolatry, called blemish in Leviticus 22:25, do too. Flags: the act is licentiousness; the act is idol worship. The school of Rabbi Yishmael (taken as the Tanna rabbi-yishmael-b-elisha) teaches that corruption always means one of these two. -/
namespace Talmud.CorruptionMeansLicentiousnessOrIdolatry
open Catalog

def words : List String := ["אלא", "שאני", "פרה", "הואיל", "ומום", "פוסל", "בה", "דבר", "ערוה", "וע\"ז", "נמי", "פוסל", "בה", "דכתיב", "(ויקרא", "כב,", "כה)", "כי", "משחתם", "בהם", "מום", "בם", "ותנא", "דבי", "ר'", "ישמעאל", "כל", "מקום", "שנא'", "השחתה", "אינו", "אלא", "דבר", "ערוה", "וע\"ז"]

abbrev heiferUnfit (blemishDisqualifies corrupted : Bool) : Bool := blemishDisqualifies && corrupted
abbrev corruption (licentious idolatry : Bool) : Bool := licentious || idolatry

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 25).take 1 = ["ישמעאל"]) else
  false

theorem textualCase (b c : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 3).take 4 = ["הואיל", "ומום", "פוסל", "בה"]) ∧
    (heiferUnfit true true = true ∧ heiferUnfit false c = false ∧ heiferUnfit b false = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases c <;> decide

theorem consequence (l i : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 29).take 5 = ["השחתה", "אינו", "אלא", "דבר", "ערוה"]) ∧
    (corruption true i = true ∧ corruption l true = true ∧ corruption false false = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases i <;> decide

end Talmud.CorruptionMeansLicentiousnessOrIdolatry
