import VerifiedTalmud.Catalog
/-! 67b:7–13. Group the five historical notices by chicks, responses to foods and a pot ritual. The baraita applies its label across these different aims. The other three clusters in the comparison occur in the next two paragraphs. The Sages give a distinct danger rationale for glass. The rest of the comparison reports ancient classifications concerning a pot and lamps. The classification makes no claim of efficacy. -/
namespace Talmud.FolkCustomAndPhysicalRisk
open Catalog

def paragraph7 : List String := ["המבקעת", "ביצים", "בכותל", "(והטח)", "בפני", "האפרוחים", "יש", "בו", "משום", "דרכי", "האמורי"]
def paragraph8 : List String := ["והמגיס", "בפני", "אפרוחים", "יש", "בו", "משום", "דרכי", "האמורי"]
def paragraph9 : List String := ["המרקדת", "והמונה", "שבעים", "ואחד", "אפרוחין", "בשביל", "שלא", "ימותו", "יש", "בו", "משום", "דרכי", "האמורי"]
def paragraph10 : List String := ["המרקדת", "לכותח", "והמשתקת", "לעדשים", "והמצווחת", "לגריסין", "יש", "בו", "משום", "דרכי", "האמורי"]
def paragraph11 : List String := ["המשתנת", "בפני", "קדירתה", "בשביל", "שתתבשל", "מהרה", "יש", "בו", "משום", "דרכי", "האמורי"]
def paragraph12 : List String := ["אבל", "נותנין", "קיסם", "של", "תות", "ושברי", "זכוכית", "בקדירה", "בשביל", "שתתבשל", "מהרה", "וחכמים", "אוסרין", "בשברי", "זכוכית", "מפני", "הסכנה"]
def paragraph13 : List String := ["תנו", "רבנן", "נותנין", "בול", "של", "מלח", "לתוך", "הנר", "בשביל", "שתאיר", "ותדליק", "ונותנין", "טיט", "וחרסית", "תחת", "הנר", "בשביל", "שתמתין", "ותדליק"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13
inductive Group where
  | chicks | foods | potRitual | mulberry | glass | lamps
  deriving DecidableEq
def custom (g : Group) := g == .chicks || g == .foods || g == .potRitual
def objection (g : Group) := custom g || g == .glass

theorem textualCase (g : Group) :
    ((words.drop 0).take 3 = ["המבקעת", "ביצים", "בכותל"] ∧
     (words.drop 11).take 3 = ["והמגיס", "בפני", "אפרוחים"] ∧
     (words.drop 20).take 4 = ["והמונה", "שבעים", "ואחד", "אפרוחין"] ∧
     (words.drop 32).take 6 = ["המרקדת", "לכותח", "והמשתקת", "לעדשים", "והמצווחת", "לגריסין"] ∧
     (words.drop 43).take 3 = ["המשתנת", "בפני", "קדירתה"] ∧
     (words.drop 49).take 5 = ["יש", "בו", "משום", "דרכי", "האמורי"]) ∧
    (custom g = true ↔ g ≠ .mulberry ∧ g ≠ .glass ∧ g ≠ .lamps) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (g : Group) :
    ((words.drop 54).take 5 = ["אבל", "נותנין", "קיסם", "של", "תות"] ∧
     (words.drop 65).take 6 = ["וחכמים", "אוסרין", "בשברי", "זכוכית", "מפני", "הסכנה"] ∧
     (words.drop 73).take 6 = ["נותנין", "בול", "של", "מלח", "לתוך", "הנר"] ∧
     (words.drop 82).take 5 = ["ונותנין", "טיט", "וחרסית", "תחת", "הנר"]) ∧
    (objection g ≠ custom g ↔ g = .glass) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.FolkCustomAndPhysicalRisk
