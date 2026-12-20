import VerifiedTalmud.Catalog
import VerifiedTalmud.StringenciesBeforeTheFinalBath
/-! 21b:1. Rabbi Ila treats both cases under obstruction. Weight can cause contact without a knot and tightening can obstruct without weight. Either illustration by itself drops one of those possibilities. Compare Rabbi Ila’s count in the name of Rabbi Ḥanina bar Pappa with the six initial safeguards used in Rava’s approach. The last five remain intact, with the total increasing by just one. -/
namespace Talmud.TightKnotsAndFloatingVessels
open Catalog

def words : List String := ["דקיטרא", "במיא", "אהדוקי", "מיהדק", "אבל", "רישא", "דמיא", "אקפויי", "מקפו", "ליה", "למנא", "לא", "הויא", "חציצה", "צריכא"]
def context21bp2 : List String := ["רבי", "אילא", "לטעמיה", "דאמר", "רבי", "אילא", "א\"ר", "חנינא", "בר", "פפא", "עשר", "מעלות", "שנו", "כאן", "חמש", "ראשונות", "בין", "לקדש", "בין", "לחולין", "שנעשו", "על", "טהרת", "הקדש", "אחרונות", "לקדש", "אבל", "לא", "לחולין", "שנעשו", "על", "טהרת", "הקדש"]
def context21bp4 : List String := ["רבא", "אמר", "מדסיפא", "הוי", "משום", "חציצה", "רישא", "לאו", "משום", "חציצה", "ורישא", "היינו", "טעמא", "גזירה", "שלא", "יטביל", "מחטין", "וצינורות", "בכלי", "שאין", "בפיו", "כשפופרת", "הנוד", "כדתנן", "עירוב", "מקוואות", "כשפופרת", "הנוד", "כעוביה"]
def context21ap4 : List String := ["רישא", "וסיפא", "משום", "חציצה", "וצריכא", "דאי", "אשמעינן", "רישא", "הוה", "אמינא", "היינו", "טעמא", "דלקדש", "לא", "משום", "כבידו", "של", "כלי", "דאיכא", "אבל", "סיפא", "דליכא", "כבידו", "של", "כלי", "אימא", "לקדש", "נמי", "לא", "הוי", "חציצה", "ואי", "אשמעינן", "סיפא", "הוה", "אמינא", "היינו", "טעמא", "דלקדש", "לא", "משום"]
def context22ap2 : List String := ["סבר", "לה", "כהא", "דאמר", "ר\"נ", "אמר", "רבה", "בר", "אבוה", "י\"א", "מעלות", "שנו", "כאן", "שש", "ראשונות", "בין", "לקודש", "בין", "לחולין", "שנעשו", "על", "טהרת", "הקודש", "אחרונות", "לקודש", "אבל", "לא", "לחולין", "שנעשו", "על", "טהרת", "הקודש"]


open StringenciesBeforeTheFinalBath StringenciesBeforeTheFinalBath.Caution
def grouped (separate : Bool) := if separate then earlier else earlier.erase knots
def concern (heavy tight : Bool) := heavy || tight

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ila-jerusalem» then decide ((context21bp2.drop 0).take 2 = ["רבי", "אילא"]) else
  if p = «rabbi-hanina-b-pappa» then decide ((context21bp2.drop 7).take 3 = ["חנינא", "בר", "פפא"]) else
  if p = «rava» then decide ((context21bp4.drop 0).take 1 = ["רבא"]) else
  false

theorem differentMechanisms (heavy tight : Bool) :
    (inPassage «rabbi-ila-jerusalem» = true ∧
     (context21ap4.drop 0).take 5 = ["רישא", "וסיפא", "משום", "חציצה", "וצריכא"] ∧
     (words.drop 0).take 4 = ["דקיטרא", "במיא", "אהדוקי", "מיהדק"] ∧
     (words.drop 6).take 5 = ["דמיא", "אקפויי", "מקפו", "ליה", "למנא"]) ∧
    ((concern heavy tight ≠ heavy ↔ heavy = false ∧ tight = true) ∧ (concern heavy tight ≠ tight ↔ tight = false ∧ heavy = true)) := by
  refine ⟨by decide, ?_⟩
  cases heavy <;> cases tight <;> decide

theorem groupCounts (separate : Bool) :
    (inPassage «rabbi-ila-jerusalem» = true ∧
     inPassage «rabbi-hanina-b-pappa» = true ∧
     inPassage «rava» = true ∧
     (context22ap2.drop 13).take 2 = ["שש", "ראשונות"] ∧
     (words.drop 11).take 4 = ["לא", "הויא", "חציצה", "צריכא"]) ∧
    ((grouped separate ++ later).length = (if separate then 11 else 10) ∧ (grouped separate ++ later).drop (grouped separate).length = later) := by
  refine ⟨by decide, ?_⟩
  cases separate <;> decide

end Talmud.TightKnotsAndFloatingVessels
