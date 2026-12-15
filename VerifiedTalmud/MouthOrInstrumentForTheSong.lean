import VerifiedTalmud.Catalog
/-! 51a:13–14. “The trumpeters and singers were as one, to make one sound” is read as setting the singers’ voice as the essence. The flags mark that view and the instrumental part. The song of the Lord began by mouth, and the instruments of David king of Israel only sweetened the voice, so the instruments are not the essence. -/
namespace Talmud.MouthOrInstrumentForTheSong
open Catalog

def paragraph13 : List String := ["מ\"ט", "דמאן", "דאמר", "עיקר", "שירה", "בפה", "דכתיב", "(דברי", "הימים", "ב", "ה,", "יג)", "ויהי", "כאחד", "למחצצרים", "ולמשוררים", "להשמיע", "קול", "אחד"]
def paragraph14 : List String := ["ואידך", "נמי", "הא", "כתיב", "ויאמר", "חזקיהו", "הכי", "קאמר", "החל", "שיר", "ה'", "בפה", "על", "ידי", "כלי", "דויד", "מלך", "ישראל", "לבסומי", "קלא"]

def words : List String := paragraph13 ++ paragraph14
abbrev essential (mouthView viaInstrument : Bool) : Bool := if mouthView then !viaInstrument else viaInstrument

def inPassage (p : Person) : Bool :=
  if p = «hezekiah» then decide ((words.drop 24).take 1 = ["חזקיהו"]) else
  if p = «king-david» then decide ((words.drop 34).take 1 = ["דויד"]) else
  false

theorem textualCase  :
    (inPassage «hezekiah» = true ∧
     inPassage «king-david» = true ∧
     (words.drop 12).take 7 = ["ויהי", "כאחד", "למחצצרים", "ולמשוררים", "להשמיע", "קול", "אחד"]) ∧
    (essential true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (v : Bool) :
    (inPassage «hezekiah» = true ∧
     inPassage «king-david» = true ∧
     (words.drop 27).take 12 = ["החל", "שיר", "ה'", "בפה", "על", "ידי", "כלי", "דויד", "מלך", "ישראל", "לבסומי", "קלא"]) ∧
    (essential true true = false ∧ essential false v = v) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.MouthOrInstrumentForTheSong
