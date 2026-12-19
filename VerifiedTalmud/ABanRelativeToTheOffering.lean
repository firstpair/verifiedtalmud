import VerifiedTalmud.Catalog
/-! 114b:8. In the response to Rabba on Rabbi Shimon, compare an afternoon Paschal sacrifice with a voluntary gift. Apply the period’s permission only to the second. The offering-specific prohibition alone cannot identify the historical period. Within this pair only the voluntary offering distinguishes the periods. -/
namespace Talmud.ABanRelativeToTheOffering
open Catalog

def words : List String := ["והא", "בשעת", "איסור", "הבמות", "קאמר", "איסור", "במה", "לו", "היתר", "במה", "לחבירו:"]

def context114bp4 : List String := ["רבה", "אמר", "טעמיה", "דרבי", "שמעון", "כדתניא", "רבי", "שמעון", "אומר", "מנין", "לזובח", "פסח", "בבמת", "יחיד", "בשעת", "איסור", "הבמות", "שהוא", "בלא", "תעשה", "ת\"ל", "(דברים", "טז,", "ה)", "לא", "תוכל", "לזבוח", "את", "הפסח"]
def context114bp7 : List String := ["לעולם", "לאחר", "חצות", "ובשעת", "היתר", "הבמות", "קאי"]
inductive Offering where
  | paschal | voluntary
  deriving DecidableEq
def allowed (period : Bool) (o : Offering) := period && o == .voluntary
def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((context114bp4.drop 0).take 2 = ["רבה", "אמר"]) else
  if p = «shimon-bar-yochai» then decide ((context114bp4.drop 5).take 4 = ["כדתניא", "רבי", "שמעון", "אומר"]) else
  false

theorem textualCase (period : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 5 = ["והא", "בשעת", "איסור", "הבמות", "קאמר"] ∧
     (words.drop 5).take 6 = ["איסור", "במה", "לו", "היתר", "במה", "לחבירו:"]) ∧
    (((context114bp4.drop 10).take 7 = ["לזובח", "פסח", "בבמת", "יחיד", "בשעת", "איסור", "הבמות"] ∧ (context114bp7.drop 0).take 7 = ["לעולם", "לאחר", "חצות", "ובשעת", "היתר", "הבמות", "קאי"]) ∧ ((allowed period .paschal = false ∧ allowed period .voluntary = true) ↔ period = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases period <;> decide

theorem consequence (o : Offering) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 5).take 6 = ["איסור", "במה", "לו", "היתר", "במה", "לחבירו:"]) ∧
    (((context114bp4.drop 10).take 7 = ["לזובח", "פסח", "בבמת", "יחיד", "בשעת", "איסור", "הבמות"] ∧ (context114bp7.drop 0).take 7 = ["לעולם", "לאחר", "חצות", "ובשעת", "היתר", "הבמות", "קאי"]) ∧ (allowed true o = allowed false o ↔ o = .paschal)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.ABanRelativeToTheOffering
