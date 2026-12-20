import VerifiedTalmud.Catalog
/-! 110a:7–8, 110a:12, 110a:28. Assume enough remains to meet the quantity requirement. One view evaluates completeness on departure and one also counts subsequent loss. Abaye cites Rabbi Eliezer and invokes Rav in answer to Rabba bar Rav Ḥanan. Both readings agree with the exemption if the loss already occurred inside. In the exception discussed by Rava, assume each positive count denotes a sufficient sprinkling and the sprayed amount is a strict part of the total. -/
namespace Talmud.LossAfterLeavingTheCourtyard
open Catalog

def paragraph7 : List String := ["וכולן", "שחסרו:", "איבעיא", "להו", "חסרון", "דחוץ", "שמיה", "חסרון", "או", "לא", "שמיה", "חסרון"]
def paragraph8 : List String := ["מי", "אמרינן", "כיון", "דנפק", "איפסלו", "להו", "מה", "לי", "חסר", "מה", "לי", "יתר", "או", "דילמא", "יוצא", "דאיתיה", "בעיניה", "אין", "דליתיה", "בעיניה", "לא"]
def paragraph12 : List String := ["ת\"ש", "וכולן", "שחסרו", "והקריבן", "בחוץ", "פטור", "לאו", "דחסר", "בחוץ", "לא", "דחסר", "בפנים:"]
def paragraph28 : List String := ["מתני׳", "הזורק", "מקצת", "דם", "בחוץ"]
def context110ap9 : List String := ["אמר", "אביי", "ת\"ש", "ר'", "אליעזר", "פוטר", "עד", "שיקריב", "את", "כולן"]
def context110ap10 : List String := ["אמר", "ליה", "רבה", "בר", "רב", "חנן", "לאביי", "מדר'", "אליעזר", "פשיט", "מר"]
def context110ap11 : List String := ["אמר", "ליה", "בפירוש", "שמיע", "לי", "מיניה", "דרב", "עד", "כאן", "לא", "פליגי", "רבנן", "עליה", "דר'", "אליעזר", "אלא", "דאיתיה", "בעיניה", "אבל", "בחסרון", "מודו", "ליה", "לאו", "דחסר", "בחוץ", "לא", "דחסר", "בפנים"]
def context110bp2 : List String := ["גמ׳", "אמר", "רבא", "ומודה", "רבי", "אלעזר", "בדמים"]
def context110bp1 : List String := ["חייב", "ר\"א", "אומר", "אף", "המנסך", "מי", "החג", "בחג", "בחוץ", "חייב", "רבי", "נחמיה", "אומר", "שירי", "הדם", "שהקריבו", "בחוץ", "חייב:"]
def words : List String := paragraph7 ++ paragraph8 ++ paragraph12 ++ paragraph28

def intact (lossInside lossOutside countOutside : Bool) :=
  !lossInside && !(lossOutside && countOutside)
def someBlood (drops : Nat) : Prop := 0 < drops

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((context110ap9.drop 0).take 2 = ["אמר", "אביי"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((context110ap9.drop 4).take 2 = ["אליעזר", "פוטר"]) else
  if p = «rabbah-b-rav-chanan» then decide ((context110ap10.drop 2).take 4 = ["רבה", "בר", "רב", "חנן"]) else
  if p = «rav» then decide ((context110ap11.drop 5).take 2 = ["מיניה", "דרב"]) else
  if p = «rava» then decide ((context110bp2.drop 1).take 2 = ["אמר", "רבא"]) else
  false

theorem timeOfLoss (i o : Bool) :
    ((words.drop 4).take 8 = ["חסרון", "דחוץ", "שמיה", "חסרון", "או", "לא", "שמיה", "חסרון"] ∧
     (words.drop 26).take 7 = ["יוצא", "דאיתיה", "בעיניה", "אין", "דליתיה", "בעיניה", "לא"]) ∧
    (intact i o true ≠ intact i o false ↔ i = false ∧ o = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases o <;> decide

theorem insideReading (o t : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbah-b-rav-chanan» = true ∧
     inPassage «rav» = true ∧
     (words.drop 39).take 6 = ["לאו", "דחסר", "בחוץ", "לא", "דחסר", "בפנים:"]) ∧
    (intact true o t = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases t <;> decide

theorem partOfTheBlood (d n : Nat) :
    (inPassage «rava» = true ∧
     (context110bp1.drop 0).take 3 = ["חייב", "ר\"א", "אומר"] ∧
     (words.drop 46).take 4 = ["הזורק", "מקצת", "דם", "בחוץ"]) ∧
    (0 < d → d < n → someBlood d ∧ ¬ n ≤ d) := by
  refine ⟨by decide, ?_⟩
  unfold someBlood
  omega

end Talmud.LossAfterLeavingTheCourtyard
