import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 10a:4, 10a:7–8, 10a:12, 10a:13. In response to Rabbi Yoḥanan’s proposed reversal, distinguish an olive-bulk of meat from the hide’s own usefulness. The additional reclining basis matters precisely below the meat threshold. An embedded shovel distinguishes Beit Shammai’s case. The alternative to reversing the schools for Beit Hillel must remove both building and dismantling concerns for utensils. Following Rav Ḥanan bar Ami, suppose specific birds have been named but not moved. Only the first brood raises the stricter concern that the owner may reconsider. For a later brood, distinguish a general intention from selection of these birds. Rabba and Rabbi Oshaya restrict the doorway analogy to prospective effect. Rava instead points to handling birds that may be rejected. -/
namespace Talmud.UsableHidesShuttersAndBroods
open Catalog

def paragraph4 : List String := ["אלא", "אי", "קשיא", "הא", "קשיא", "בית", "שמאי", "אומרים", "אין", "נותנין", "את", "העור", "לפני", "הדורסן", "ולא", "יגביהנו", "אלא", "אם", "כן", "יש", "עליו", "כזית", "בשר", "ובית", "הלל", "מתירין"]
def paragraph7 : List String := ["אלא", "אי", "קשיא", "הא", "קשיא", "בית", "שמאי", "אומרים", "אין", "מסלקין", "את", "התריסין", "ביום", "טוב", "ובית", "הלל", "מתירין", "אף", "להחזיר", "אלמא", "גבי", "שמחת", "יום", "טוב", "בית", "שמאי", "לחומרא", "ובית", "הלל", "לקולא", "ורמינהי", "השוחט", "חיה", "ועוף", "ביום", "טוב", "וכולי"]
def paragraph8 : List String := ["בשלמא", "בית", "שמאי", "אבית", "שמאי", "לא", "קשיא", "התם", "דאיכא", "דקר", "נעוץ", "הכא", "ליכא", "דקר", "נעוץ", "אלא", "בית", "הלל", "אבית", "הלל", "קשיא"]
def paragraph12 : List String := ["ובית", "הלל", "סברי", "לא", "גזרינן", "אבל", "בבריכה", "שניה", "דברי", "הכל", "בעומד", "ואומר", "זה", "וזה", "אני", "נוטל", "סגיא"]
def paragraph13 : List String := ["ובית", "הלל", "למה", "ליה", "למימר", "זה", "וזה", "אני", "נוטל", "לימא", "מכאן", "אני", "נוטל", "למחר"]
def context10ap5 : List String := ["אלמא", "גבי", "שמחת", "יום", "טוב", "בית", "שמאי", "לחומרא", "ובית", "הלל", "לקולא", "ורמינהי", "השוחט", "חיה", "ועוף", "ביום", "טוב", "וכולי", "אמר", "רבי", "יוחנן", "מוחלפת", "השיטה"]
def context10ap11 : List String := ["גמ׳", "אמר", "רב", "חנן", "בר", "אמי", "מחלוקת", "בבריכה", "ראשונה", "דבית", "שמאי", "סברי", "גזרינן", "דלמא", "אתי", "לאמלוכי"]
def context10ap18 : List String := ["רבא", "אמר", "לעולם", "למפרע", "והכא", "היינו", "טעמא", "דלמא", "מטלטל", "ושביק", "מטלטל", "ושביק", "וקא", "מטלטל", "מידי", "דלא", "חזי", "ליה"]
def context10ap17 : List String := ["הא", "אתמר", "עלה", "אמר", "רבה", "לטהר", "את", "הפתחים", "מכאן", "ולהבא", "וכן", "אמר", "רבי", "אושעיא", "לטהר", "את", "הפתחים", "מכאן", "ולהבא", "מכאן", "ולהבא", "אין", "למפרע", "לא"]
def context10ap6 : List String := ["ממאי", "דלמא", "לא", "היא", "עד", "כאן", "לא", "קאמרי", "בית", "שמאי", "התם", "אלא", "היכא", "דאיכא", "דקר", "נעוץ", "אבל", "היכא", "דליכא", "דקר", "נעוץ", "לא", "אי", "נמי", "עד", "כאן", "לא", "קאמרי", "בית", "הלל", "הכא", "אלא", "דחזי", "למזגא", "עלויה", "אבל", "התם", "לא"]
def context10ap9 : List String := ["אמר", "רבי", "יוחנן", "מוחלפת", "השיטה", "(אי", "נמי)", "עד", "כאן", "לא", "קאמרי", "בית", "הלל", "הכא", "אלא", "משום", "דאין", "בנין", "בכלים", "ואין", "סתירה", "בכלים", "אבל", "התם", "לא:"]
def context10ap10 : List String := ["מתני׳", "בית", "שמאי", "אומרים", "לא", "יטול", "אלא", "אם", "כן", "נענע", "מבעוד", "יום", "ובית", "הלל", "אומרים", "עומד", "ואומר", "זה", "וזה", "אני", "נוטל:"]
def words : List String := paragraph4 ++ paragraph7 ++ paragraph8 ++ paragraph12 ++ paragraph13

def usable (meat reclining : Bool) := meat || reclining
def complicates (constructionCounts dismantlingCounts : Bool) := constructionCounts || dismantlingCounts
def sufficient (first stringent moved specific : Bool) :=
  moved || (specific && !(first && stringent))

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((context10ap5.drop 18).take 3 = ["אמר", "רבי", "יוחנן"]) else
  if p = «rav-hanan-b-ami» then decide ((context10ap11.drop 1).take 5 = ["אמר", "רב", "חנן", "בר", "אמי"]) else
  if p = «rava» then decide ((context10ap18.drop 0).take 2 = ["רבא", "אמר"]) else
  if p = «rabbah-b-nachmani» then decide ((context10ap17.drop 3).take 2 = ["אמר", "רבה"]) else
  if p = «rabbi-oshaya» then decide ((context10ap17.drop 11).take 3 = ["אמר", "רבי", "אושעיא"]) else
  false

theorem hide (meat : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (context10ap6.drop 32).take 3 = ["דחזי", "למזגא", "עלויה"] ∧
     (words.drop 14).take 12 = ["ולא", "יגביהנו", "אלא", "אם", "כן", "יש", "עליו", "כזית", "בשר", "ובית", "הלל", "מתירין"]) ∧
    (usable meat true ≠ usable meat false ↔ meat = false) := by
  refine ⟨by decide, ?_⟩
  cases meat <;> decide

theorem shutters (build remove : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (context10ap9.drop 16).take 6 = ["דאין", "בנין", "בכלים", "ואין", "סתירה", "בכלים"] ∧
     (words.drop 40).take 5 = ["ובית", "הלל", "מתירין", "אף", "להחזיר"] ∧
     (words.drop 70).take 8 = ["התם", "דאיכא", "דקר", "נעוץ", "הכא", "ליכא", "דקר", "נעוץ"]) ∧
    (complicates build remove = false ↔ build = false ∧ remove = false) := by
  refine ⟨by decide, ?_⟩
  cases build <;> cases remove <;> decide

theorem laterBrood (first : Bool) :
    (inPassage «rav-hanan-b-ami» = true ∧
     (context10ap10.drop 9).take 3 = ["נענע", "מבעוד", "יום"] ∧
     (words.drop 89).take 12 = ["אבל", "בבריכה", "שניה", "דברי", "הכל", "בעומד", "ואומר", "זה", "וזה", "אני", "נוטל", "סגיא"]) ∧
    (sufficient first true false true ≠ sufficient first false false true ↔ first = true) := by
  refine ⟨by decide, ?_⟩
  cases first <;> decide

theorem specific (strict specific : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 110).take 5 = ["לימא", "מכאן", "אני", "נוטל", "למחר"]) ∧
    (sufficient false strict false specific = specific ∧ sufficient false strict false false = false) := by
  refine ⟨by decide, ?_⟩
  cases strict <;> cases specific <;> decide

end Talmud.UsableHidesShuttersAndBroods
