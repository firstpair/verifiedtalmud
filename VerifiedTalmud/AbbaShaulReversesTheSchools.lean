import VerifiedTalmud.Catalog
/-! 28a:11–12. School 0 is Beit Shammai, school 1 Beit Hillel. In the first version Beit Shammai let them keep their wives and Beit Hillel not; Abba Shaul reverses it. Rabbi Shimon (ר"ש, taken as Rabbi Shimon bar Yoḥai in this baraita) says the schools did not disagree here; the flags mark his view and a difference between the schools. -/
namespace Talmud.AbbaShaulReversesTheSchools
open Catalog

def paragraph11 : List String := ["ר\"א", "אומר", "בש\"א", "וכו':", "תניא", "ר\"א", "אומר", "ב\"ש", "אומרים", "יקיימו", "ובה\"א", "יוציאו", "רש\"א", "יקיימו", "אבא", "שאול", "אומר", "קל", "היה", "להם", "לב\"ה", "בדבר", "זה", "שבית", "שמאי", "אומרים", "יוציאו", "ובה\"א", "יקיימו"]
def paragraph12 : List String := ["ר\"ש", "כמאן", "אי", "כב\"ש", "היינו", "ר\"א", "אי", "כב\"ה", "היינו", "אבא", "שאול", "ה\"ק", "לא", "נחלקו", "ב\"ש", "וב\"ה", "בדבר", "זה:"]

def words : List String := paragraph11 ++ paragraph12
abbrev shammaiKeeps (abbaShaulVersion : Bool) (school : Nat) : Bool := if school = 0 then !abbaShaulVersion else abbaShaulVersion
abbrev disputed (shimonView schoolsDiffer : Bool) : Bool := !shimonView && schoolsDiffer

def inPassage (p : Person) : Bool :=
  if p = «abba-shaul» then decide ((words.drop 14).take 2 = ["אבא", "שאול"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 29).take 1 = ["ר\"ש"]) else
  false

theorem textualCase  :
    (inPassage «abba-shaul» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 14).take 9 = ["אבא", "שאול", "אומר", "קל", "היה", "להם", "לב\"ה", "בדבר", "זה"]) ∧
    (shammaiKeeps false 0 = true ∧ shammaiKeeps true 0 = false ∧ shammaiKeeps true 1 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Bool) :
    (inPassage «abba-shaul» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 40).take 6 = ["ה\"ק", "לא", "נחלקו", "ב\"ש", "וב\"ה", "בדבר"]) ∧
    (disputed true d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.AbbaShaulReversesTheSchools
