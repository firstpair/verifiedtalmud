import VerifiedTalmud.Catalog
/-! 24b:11–13. The second flag marks impurity entering the airspace; when false the source touches the outer side. Rabbi Yonatan ben Avtolemos, who has no catalog entry, derives it from the two occurrences of “its interior”. -/
namespace Talmud.AirspaceOfEarthenware
open Catalog

def paragraph11 : List String := ["גמ׳", "ת\"ר", "אויר", "כלי", "חרש", "טמא", "וגבו", "טהור", "אויר", "כל", "הכלים", "טהור", "וגבן", "טמא", "נמצא", "טהור", "בכלי", "חרש", "טמא", "בכל", "הכלים", "טהור", "בכל", "הכלים", "טמא", "בכלי", "חרש"]
def paragraph12 : List String := ["מנהני", "מילי", "דת\"ר", "תוכו", "ואע\"פ", "שלא", "נגע"]
def paragraph13 : List String := ["אתה", "אומר", "אע\"פ", "שלא", "נגע", "או", "אינו", "אלא", "אם", "כן", "נגע", "רבי", "יונתן", "בן", "אבטולמוס", "אומר", "נאמר", "(ויקרא", "יא,", "לג)", "תוכו", "לטמא", "ונאמר", "תוכו", "ליטמא", "מה", "תוכו", "האמור", "לטמא", "אע\"פ", "שלא", "נגע", "אף", "תוכו", "האמור", "ליטמא", "אע\"פ", "שלא", "נגע"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev impure (earthenware throughAirspace : Bool) := earthenware == throughAirspace
abbrev needsContact (earthenware analogyApplied : Bool) := !(earthenware && analogyApplied)

theorem textualCase (e a : Bool) :
    ((words.drop 2).take 12 = ["אויר", "כלי", "חרש", "טמא", "וגבו", "טהור", "אויר", "כל", "הכלים", "טהור", "וגבן", "טמא"]) ∧
    (impure e a = true ↔ e = a) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases a <;> decide

theorem consequence (a : Bool) :
    ((words.drop 59).take 4 = ["מה", "תוכו", "האמור", "לטמא"]) ∧
    (needsContact true a = false ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.AirspaceOfEarthenware
