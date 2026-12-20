import VerifiedTalmud.Catalog
/-! 71b:1, 71b:4, 71b:5, 71b:6. Fix the presence of the decisive drop in the collection. Successive dilution can matter on the Sages’ account. Rabbi Yehuda rejects cancellation of blood by blood here. In the inference drawn from the original formulation, count only direct touch. Test the ordinary water being prepared to a sacred standard under the two classifications. The later clause attributed in the discussion to Abba Shaul distinguishes actual sacred items from ordinary items. Record whether a restriction exists, without identifying the different degrees of impurity assigned by the schools. Compare the reading extending the sacred standard to ordinary items with the inference from the later clause. Neither mere pouring nor actual sacred status can distinguish the two interpretations. -/
namespace Talmud.SeparateDropsAndLaterRevision
open Catalog

def paragraph1 : List String := ["שראשון", "ראשון", "נפסק", "שפיר", "קאמרי", "ליה", "רבנן", "לר'", "יהודה", "ר'", "יהודה", "לטעמיה", "דאמר", "אין", "דם", "מבטל", "דם"]
def paragraph4 : List String := ["מתני׳", "בראשונה", "היו", "אומרים", "היושבת", "על", "דם", "טהור", "היתה", "מערה", "מים", "לפסח"]
def paragraph5 : List String := ["חזרו", "לומר", "הרי", "היא", "כמגע", "טמא", "מת", "לקדשים", "כדברי", "ב\"ה", "ב\"ש", "אומרים", "אף", "כטמא", "מת"]
def paragraph6 : List String := ["גמ׳", "מערה", "אין", "נוגעת", "לא", "אלמא", "חולין", "שנעשו", "על", "טהרת", "הקדש", "כקדש", "דמו"]
def context71ap19 : List String := ["רבי", "יהודה", "אומר", "הרוג", "שיצא", "ממנו", "רביעית", "דם", "והיה", "מוטל", "במטה", "ודמו", "מטפטף", "לגומא", "טמא", "מפני", "שהטפה", "של", "מיתה", "מעורבת", "בו", "וחכמים", "מטהרין", "מפני"]
def context71bp8 : List String := ["מתני'", "מני", "אבא", "שאול", "היא", "דתניא", "אבא", "שאול", "אומר", "טבול", "יום", "תחילה", "לקדש", "לטמא", "שנים", "ולפסול", "אחד"]
def context71bp7 : List String := ["אימא", "סיפא", "חזרו", "לומר", "הרי", "היא", "כמגע", "טמא", "מת", "לקדשים", "לקדשים", "אין", "לחולין", "לא", "אלמא", "חולין", "שנעשו", "על", "טהרת", "הקדש", "לאו", "כקדש", "דמו"]
def words : List String := paragraph1 ++ paragraph4 ++ paragraph5 ++ paragraph6

def remains (successive cancels : Bool) := !(successive && cancels)
def affected (touch actualSacred includeOrdinary : Bool) :=
  touch && (actualSacred || includeOrdinary)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 10).take 2 = ["יהודה", "לטעמיה"]) else
  if p = «abba-shaul» then decide ((context71bp8.drop 2).take 3 = ["אבא", "שאול", "היא"]) else
  false

theorem drops (d : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (context71ap19.drop 15).take 6 = ["מפני", "שהטפה", "של", "מיתה", "מעורבת", "בו"] ∧
     (words.drop 0).take 3 = ["שראשון", "ראשון", "נפסק"] ∧
     (words.drop 13).take 4 = ["אין", "דם", "מבטל", "דם"]) ∧
    (remains d true ≠ remains d false ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem pouring (c : Bool) :
    ((words.drop 18).take 11 = ["בראשונה", "היו", "אומרים", "היושבת", "על", "דם", "טהור", "היתה", "מערה", "מים", "לפסח"]) ∧
    (affected true false c ≠ affected false false c ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem revised (s : Bool) :
    (inPassage «abba-shaul» = true ∧
     (words.drop 29).take 10 = ["חזרו", "לומר", "הרי", "היא", "כמגע", "טמא", "מת", "לקדשים", "כדברי", "ב\"ה"]) ∧
    (affected true s true ≠ affected true s false ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem inference (t s : Bool) :
    (inPassage «abba-shaul» = true ∧
     (context71bp7.drop 10).take 4 = ["לקדשים", "אין", "לחולין", "לא"] ∧
     (words.drop 45).take 12 = ["מערה", "אין", "נוגעת", "לא", "אלמא", "חולין", "שנעשו", "על", "טהרת", "הקדש", "כקדש", "דמו"]) ∧
    (affected t s true ≠ affected t s false ↔ t = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases s <;> decide

end Talmud.SeparateDropsAndLaterRevision
