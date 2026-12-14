import VerifiedTalmud.Catalog
/-! 156b:4. The first flag marks the astrologers’ forecast, the second that her hairpin struck the serpent. Had nothing intervened, the forecast was that a serpent would bite her on her wedding day. The flags are as above. The pin she pushed into the wall entered the serpent’s eye, so the forecast failed: the passage cites this to show that the constellations do not rule Israel. The merit that saved her is told in the next paragraph and is not modeled. -/
namespace Talmud.PinInTheSerpentsEye
open Catalog

def words : List String := ["ומדר\"ע", "נמי", "אין", "מזל", "לישראל", "דר\"ע", "הויא", "ליה", "ברתא", "אמרי", "ליה", "כלדאי", "ההוא", "יומא", "דעיילה", "לבי", "גננא", "טריק", "לה", "חיויא", "ומיתא", "הוה", "דאיגא", "אמילתא", "טובא", "ההוא", "יומא", "שקלתה", "למכבנתא", "דצתא", "בגודא", "איתרמי", "איתיב", "בעיניה", "דחיויא", "לצפרא", "כי", "קא", "שקלה", "לה", "הוה", "קא", "סריך", "ואתי", "חיויא", "בתרה"]

abbrev bitten (foretold pinStruck : Bool) := foretold && !pinStruck

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 5).take 2 = ["דר\"ע", "הויא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 9).take 11 = ["אמרי", "ליה", "כלדאי", "ההוא", "יומא", "דעיילה", "לבי", "גננא", "טריק", "לה", "חיויא"]) ∧
    (bitten true false = true ∧ bitten false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 31).take 4 = ["איתרמי", "איתיב", "בעיניה", "דחיויא"]) ∧
    (bitten f true = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.PinInTheSerpentsEye
