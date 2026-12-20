import VerifiedTalmud.Catalog
/-! 16b:9, 16b:24, 16b:25. Model the regular practice and this single stated exception for Tavi. The exceptional reception changes only the servant case. No general criterion of sufficient merit is inferred. Take a deliberately strong model in which the guards remove an external threat completely. The petition about one’s own inclination still supplies an independent ground. The first coordinate asks for peace and the second for a change of motive. The continuation includes both groups in the first petition and singles out one group for the second. -/
namespace Talmud.TaviAndTheGuardedHousehold
open Catalog

def paragraph9 : List String := ["וכשמת", "טבי", "עבדו", "וכו':"]
def paragraph24 : List String := ["ואע\"ג", "דקיימי", "קצוצי", "עליה", "דרבי."]
def paragraph25 : List String := ["רב", "ספרא", "בתר", "צלותיה", "אמר", "הכי", "יהי", "רצון", "מלפניך", "ה'", "אלהינו", "שתשים", "שלום"]
def context16bp8 : List String := ["גמ׳", "מ\"ט", "דרבן", "(שמעון", "בן)", "גמליאל", "קסבר", "אנינות", "לילה", "דרבנן", "דכתיב", "(עמוס", "ח,", "י)", "ואחריתה", "כיום", "מר", "ובמקום", "אסטניס", "לא", "גזרו", "ביה", "רבנן:"]
def context16bp23 : List String := ["רבי", "בתר", "צלותיה", "אמר", "הכי", "יהי", "רצון", "מלפניך", "ה'", "אלהינו", "ואלהי", "אבותינו", "שתצילנו", "מעזי", "פנים", "ומעזות", "פנים", "מאדם", "רע", "ומפגע", "רע", "מיצר", "רע", "מחבר", "רע", "משכן", "רע", "ומשטן", "המשחית", "ומדין", "קשה", "ומבעל", "דין", "קשה", "בין", "שהוא", "בן", "ברית", "בין", "שאינו", "בן", "ברית"]
def context17ap1 : List String := ["בפמליא", "של", "מעלה", "ובפמליא", "של", "מטה", "ובין", "התלמידים", "העוסקים", "בתורתך", "בין", "עוסקין", "לשמה", "בין", "עוסקין", "שלא", "לשמה", "וכל", "העוסקין", "שלא", "לשמה", "יהי", "רצון", "שיהו", "עוסקין", "לשמה."]
def context16bp6 : List String := ["וכשמת", "טבי", "עבדו", "קבל", "עליו", "תנחומין", "אמרו", "לו", "תלמידיו", "למדתנו", "רבינו", "שאין", "מקבלין", "תנחומין", "על", "העבדים", "אמר", "להם", "אין", "טבי", "עבדי", "כשאר", "כל", "העבדים", "כשר", "היה"]
def context16bp10 : List String := ["ת\"ר", "עבדים", "ושפחות", "אין", "עומדין", "עליהם", "בשורה", "ואין", "אומרים", "עליהם", "ברכת", "אבלים", "ותנחומי", "אבלים"]
def words : List String := paragraph9 ++ paragraph24 ++ paragraph25

def receives (servant exception : Bool) := !servant || exception
def prays (externalThreat innerThreat guard : Bool) := (externalThreat && !guard) || innerThreat
def requests (forItsSake : Bool) := (true, !forItsSake)

def inPassage (p : Person) : Bool :=
  if p = «tavi» then decide ((words.drop 1).take 1 = ["טבי"]) else
  if p = «rabban-gamliel» then decide ((context16bp8.drop 5).take 1 = ["גמליאל"]) else
  if p = «rabi» then decide ((context16bp23.drop 0).take 1 = ["רבי"]) else
  if p = «rav-safra» then decide ((words.drop 9).take 2 = ["רב", "ספרא"]) else
  false

theorem exceptionalMourning (servant : Bool) :
    (inPassage «tavi» = true ∧
     inPassage «rabban-gamliel» = true ∧
     (context16bp6.drop 18).take 8 = ["אין", "טבי", "עבדי", "כשאר", "כל", "העבדים", "כשר", "היה"] ∧
     (context16bp10.drop 3).take 4 = ["אין", "עומדין", "עליהם", "בשורה"] ∧
     (words.drop 0).take 3 = ["וכשמת", "טבי", "עבדו"]) ∧
    ((receives servant true ≠ receives servant false ↔ servant = true) ∧ receives true true = true) := by
  refine ⟨by decide, ?_⟩
  cases servant <;> decide

theorem protection (outer inner : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 4).take 5 = ["ואע\"ג", "דקיימי", "קצוצי", "עליה", "דרבי."]) ∧
    (prays outer inner true = inner ∧ (prays outer inner false ≠ prays outer inner true ↔ outer = true ∧ inner = false)) := by
  refine ⟨by decide, ?_⟩
  cases outer <;> cases inner <;> decide

theorem twoPetitions (motive : Bool) :
    (inPassage «rav-safra» = true ∧
     (context17ap1.drop 10).take 7 = ["בין", "עוסקין", "לשמה", "בין", "עוסקין", "שלא", "לשמה"] ∧
     (words.drop 20).take 2 = ["שתשים", "שלום"]) ∧
    ((requests motive).1 = true ∧ ((requests motive).2 = true ↔ motive = false)) := by
  refine ⟨by decide, ?_⟩
  cases motive <;> decide

end Talmud.TaviAndTheGuardedHousehold
