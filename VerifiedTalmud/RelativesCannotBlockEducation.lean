import VerifiedTalmud.Catalog
/-! 29a:5–6. The first flag marks that the relatives’ objection counts, the second that a father’s vowing his son a nazirite is a transmitted halakha; on that view the objection cancels the naziriteship. The first flag marks an important education, the second that it brings suffering; naziriteship is not an important education, so the son is not amenable to its suffering and the relatives may object. רבי יוסי ברבי חנינא is taken as rabbi-yose-b-chanina, the catalog entry for Rabbi Yose bar Ḥanina. -/
namespace Talmud.RelativesCannotBlockEducation
open Catalog

def paragraph5 : List String := ["בשלמא", "לרבי", "יוחנן", "דאמר", "הלכה", "היא", "בנזיר", "היינו", "דקתני", "מיחה", "או", "שמיחוהו", "קרוביו"]
def paragraph6 : List String := ["אלא", "לרבי", "יוסי", "בר'", "חנינא", "אמר", "ריש", "לקיש", "כל", "כמיניהון", "קרובים", "דאמרין", "ליה", "לא", "תיגמריה", "מצות", "קסבר", "כל", "חינוך", "דלא", "חשיב", "לא", "ניחא", "ליה"]

def words : List String := paragraph5 ++ paragraph6
abbrev vowCancelled (objectionCounts naziriteHalakha : Bool) := objectionCounts && naziriteHalakha
abbrev sonAmenable (educationImportant suffering : Bool) := educationImportant || !suffering

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 3 = ["לרבי", "יוחנן", "דאמר"]) else
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 14).take 4 = ["לרבי", "יוסי", "בר'", "חנינא"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 18).take 3 = ["אמר", "ריש", "לקיש"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 4).take 9 = ["הלכה", "היא", "בנזיר", "היינו", "דקתני", "מיחה", "או", "שמיחוהו", "קרוביו"]) ∧
    (vowCancelled o true = o) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 29).take 8 = ["קסבר", "כל", "חינוך", "דלא", "חשיב", "לא", "ניחא", "ליה"]) ∧
    (sonAmenable false s = !s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.RelativesCannotBlockEducation
