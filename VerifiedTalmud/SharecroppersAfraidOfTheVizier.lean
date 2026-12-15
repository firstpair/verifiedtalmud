import VerifiedTalmud.Catalog
/-! 61b:13–14. Since the sharecropper does not usually place wine with the vizier Parzak’s household, there is no concern of collusion. The first flag marks habitual mutual placing, the second fear of the owner. Parzak the vizier (פרזק רופילא) has no catalog entry and is not named. On the contrary: even on the view that collusion is not feared, here the sharecropper fears the vizier’s men and would cover for them, so the wine is forbidden. -/
namespace Talmud.SharecroppersAfraidOfTheVizier
open Catalog

def paragraph13 : List String := ["דבי", "פרזק", "רופילא", "אותיבו", "חמרא", "גבי", "אריסייהו", "סבור", "רבנן", "קמיה", "דרבא", "למימר", "כי", "חיישינן", "לגומלין", "הני", "מילי", "היכא", "דקא", "מותיב", "האי", "גבי", "האי", "אבל", "הכא", "כיון", "דאריסיה", "לאו", "דרכיה", "לאותוביה", "בי", "פרזק", "רופילא", "לגומלין", "לא", "חיישינן"]
def paragraph14 : List String := ["אמר", "להו", "רבא", "אדרבה", "אפילו", "למ\"ד", "לא", "חיישינן", "לגומלין", "ה\"מ", "היכא", "דלא", "מירתת", "מיניה", "אבל", "הכא", "כיון", "דמירתת", "מיניה", "מחפי", "עליה", "זכותא"]

def words : List String := paragraph13 ++ paragraph14
abbrev forbiddenRabbis (habitual afraid : Bool) : Bool := habitual
abbrev forbiddenRava (fearCollusion afraid : Bool) : Bool := fearCollusion || afraid

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 9).take 2 = ["קמיה", "דרבא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 30).take 6 = ["בי", "פרזק", "רופילא", "לגומלין", "לא", "חיישינן"]) ∧
    (forbiddenRabbis false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 52).take 6 = ["כיון", "דמירתת", "מיניה", "מחפי", "עליה", "זכותא"]) ∧
    (forbiddenRava false true = true ∧ forbiddenRava false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SharecroppersAfraidOfTheVizier
