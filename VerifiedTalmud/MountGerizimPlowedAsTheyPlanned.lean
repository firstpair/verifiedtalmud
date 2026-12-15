import VerifiedTalmud.Catalog
/-! 69a:12–13. The first flag marks the Samaritans standing before him, the second that they sought the Temple’s destruction. Told who they were, the king handed them over to the Jews. The first flag marks that the Samaritans had sought to plow the Temple site, the second Mount Gerizim. Measure for measure, Mount Gerizim was plowed and sown with vetch, as they had sought to do to the Temple. -/
namespace Talmud.MountGerizimPlowedAsTheyPlanned
open Catalog

def paragraph12 : List String := ["אמר", "להם", "למה", "באתם", "אמרו", "אפשר", "בית", "שמתפללים", "בו", "עליך", "ועל", "מלכותך", "שלא", "תחרב", "יתעוך", "עובדי", "כוכבים", "להחריבו", "אמר", "להם", "מי", "הללו", "אמרו", "לו", "כותיים", "הללו", "שעומדים", "לפניך", "אמר", "להם", "הרי", "הם", "מסורין", "בידיכם"]
def paragraph13 : List String := ["מיד", "נקבום", "בעקביהם", "ותלאום", "בזנבי", "סוסיהם", "והיו", "מגררין", "אותן", "על", "הקוצים", "ועל", "הברקנים", "עד", "שהגיעו", "להר", "גרזים", "כיון", "שהגיעו", "להר", "גריזים", "חרשוהו", "וזרעוהו", "כרשינין", "כדרך", "שבקשו", "לעשות", "לבית", "אלהינו", "ואותו", "היום", "עשאוהו", "יו\"ט"]

def words : List String := paragraph12 ++ paragraph13
abbrev handedOver (samaritans soughtDestruction : Bool) : Bool := samaritans && soughtDestruction
abbrev plowed (soughtToPlow gerizim : Bool) : Bool := soughtToPlow && gerizim

theorem textualCase (d : Bool) :
    ((words.drop 30).take 4 = ["הרי", "הם", "מסורין", "בידיכם"]) ∧
    (handedOver true d = d ∧ handedOver false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (g : Bool) :
    ((words.drop 55).take 3 = ["חרשוהו", "וזרעוהו", "כרשינין"]) ∧
    (plowed true g = g ∧ plowed false g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.MountGerizimPlowedAsTheyPlanned
