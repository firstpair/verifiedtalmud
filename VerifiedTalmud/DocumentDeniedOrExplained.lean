import VerifiedTalmud.Catalog
/-! 154b:5–6. The teaching is from the Mishna of bar Kappara, about which Rabbi Shimon ben Lakish asked Rabbi Yoḥanan. Without witnesses the document is followed. -/
namespace Talmud.DocumentDeniedOrExplained
open Catalog

def paragraph5 : List String := ["(ת\"ש)", "שאל", "רבי", "שמעון", "בן", "לקיש", "את", "רבי", "יוחנן", "זו", "ששנויה", "במשנת", "בר", "קפרא", "הרי", "שהיה", "אוכל", "שדה", "ובא", "בחזקת", "שהיא", "שלו", "וקרא", "עליו", "אחד", "ערער", "לומר", "שלי", "היא", "והוציא", "זה", "את", "אונו", "לומר", "שמכרתה", "לי", "או", "שנתתה", "לי", "במתנה", "אם", "אמר", "איני", "מכיר", "בשטר", "זה", "מעולם", "יתקיים", "השטר", "בחותמיו"]
def paragraph6 : List String := ["אם", "אמר", "שטר", "פסים", "הוא", "זה", "או", "שטר", "אמנה", "שמכרתי", "לך", "ולא", "נתת", "לי", "דמים", "אם", "יש", "עדים", "הלך", "אחר", "עדים", "ואם", "לאו", "הלך", "אחר", "השטר"]

def words : List String := paragraph5 ++ paragraph6
abbrev documentStands (denied ratified : Bool) := !denied || ratified
abbrev protestWins (claimsTrustDocument witnessesSupport : Bool) := claimsTrustDocument && witnessesSupport

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 2).take 4 = ["רבי", "שמעון", "בן", "לקיש"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 7).take 2 = ["רבי", "יוחנן"]) else
  if p = «bar-kappara» then decide ((words.drop 12).take 2 = ["בר", "קפרא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «bar-kappara» = true ∧
     (words.drop 47).take 3 = ["יתקיים", "השטר", "בחותמיו"]) ∧
    (documentStands true r = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «bar-kappara» = true ∧
     (words.drop 65).take 11 = ["אם", "יש", "עדים", "הלך", "אחר", "עדים", "ואם", "לאו", "הלך", "אחר", "השטר"]) ∧
    (protestWins true w = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.DocumentDeniedOrExplained
