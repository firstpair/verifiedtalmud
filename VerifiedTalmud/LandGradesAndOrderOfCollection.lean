import VerifiedTalmud.Catalog
/-! 8a:1–2, 8a:3–6, 8a:7–8, 8a:9–10, 8a:11–12, 8a:13–16, 8a:21. Order the claims as damages, creditor and marriage settlement. With only best and poor the latter two fall to poor. Treating a remaining middle plot as the estate’s best would likewise demote the creditor, unlike the middle-and-poor clause. In Rav Ḥisda’s account let the middle grade remain available to the creditor if the debtor had better land at the original obligation and sold it. Under this explanation the histories differ precisely when the creditor’s outcomes do. Hold fixed an estate left with two grades. Its upper plot is locally best. If the plot also ranks best on the market, both tests withhold it from the creditor. If it is only market-middle the standards separate. Ravina instead varies acceptance of Ulla’s enactment. Grant the middle grade to encourage lending. On the two common holdings, only the creditor moves. The simultaneous case preserves the original grades. For separate successive buyers exhaust the latest and then the preceding holding before reaching the first. Measure the claim and available holdings in common value units. The proposed defense points to remaining land when the particular sale occurred. That timing argument is unavailable for a simultaneous sale, but might recur on each earlier purchase by the same buyer. In the last-purchased-best case, test a threat to return the poor land. If this could lower every claim indiscriminately, it would lower damages too. The question continues on 8b and does not assume the threat is enforceable. -/
namespace Talmud.LandGradesAndOrderOfCollection
open Catalog

def paragraph1 : List String := ["עידית", "וזיבורית", "נזקין", "בעידית", "ובעל", "חוב", "וכתובת", "אשה", "בזיבורית"]
def paragraph2 : List String := ["קתני", "מיהא", "מציעא", "בינונית", "וזיבורית", "נזקין", "וב\"ח", "בבינונית", "וכתובת", "אשה", "בזיבורית", "ואי", "אמרת", "בשלו", "הן", "שמין", "תעשה", "בינונית", "שלו", "כעידית", "וידחה", "ב\"ח", "אצל", "זיבורית"]
def paragraph3 : List String := ["הכא", "במאי", "עסקינן", "כגון", "שהיתה", "לו", "עידית", "ומכרה"]
def paragraph4 : List String := ["וכן", "א\"ר", "חסדא", "כגון", "שהיתה", "לו", "עידית", "ומכרה"]
def paragraph5 : List String := ["הכי", "נמי", "מסתברא", "מדקתני", "אחריתי", "בינונית", "וזיבורית", "נזקין", "בבינונית", "ב\"ח", "וכתובת", "אשה", "בזיבורית", "קשיין", "אהדדי"]
def paragraph6 : List String := ["אלא", "לאו", "ש\"מ", "כאן", "שהיתה", "לו", "עידית", "ומכרה", "כאן", "שלא", "היתה", "לו", "עידית", "ומכרה"]
def paragraph7 : List String := ["ואי", "בעית", "אימא", "אידי", "ואידי", "שלא", "היתה", "לו", "עידית", "ומכרה", "ולא", "קשיא", "הא", "דשויא", "בינונית", "שלו", "כעידית", "דעלמא", "וכאן", "דלא", "שויא", "בינונית", "שלו", "כעידית", "דעלמא"]
def paragraph8 : List String := ["ואב\"א", "אידי", "ואידי", "כגון", "שהיתה", "בינונית", "שלו", "כבינונית", "דעלמא", "והכא", "בהא", "פליגי", "מ\"ס", "בשלו", "הן", "שמין", "ומ\"ס", "בשל", "עולם", "הן", "שמין"]
def paragraph9 : List String := ["רבינא", "אמר", "בדעולא", "פליגי", "דאמר", "עולא", "דבר", "תורה", "ב\"ח", "בזיבורית", "שנאמר", "(דברים", "כד,", "יא)", "בחוץ", "תעמוד", "והאיש", "אשר", "אתה", "נושה", "בו", "יוציא", "אליך", "את", "העבוט", "החוצה", "מה", "דרכו", "של", "אדם", "להוציא", "לחוץ", "פחות", "שבכלים", "ומה", "טעם", "אמרו", "ב\"ח", "בבינונית", "כדי", "שלא", "תנעול", "דלת", "בפני", "לוין"]
def paragraph10 : List String := ["מר", "אית", "ליה", "תקנתא", "דעולא", "ומר", "לית", "ליה", "תקנתא", "דעולא"]
def paragraph11 : List String := ["ת\"ר", "מכר", "לאחד", "או", "לשלשה", "בני", "אדם", "כאחד", "כולן", "נכנסו", "תחת", "הבעלים"]
def paragraph12 : List String := ["בזה", "אחר", "זה", "כולן", "גובין", "מן", "האחרון", "אין", "לו", "גובה", "משלפניו", "אין", "לו", "גובה", "משלפני", "פניו"]
def paragraph13 : List String := ["מכרן", "לאחד", "היכי", "דמי"]
def paragraph14 : List String := ["אילימא", "בבת", "אחת", "השתא", "לשלשה", "דאיכא", "למימר", "חד", "מינייהו", "קדים", "אמרת", "כולן", "נכנסו", "תחת", "הבעלים", "מכרן", "לאחד", "מיבעיא"]
def paragraph15 : List String := ["אלא", "פשיטא", "בזה", "אחר", "זה"]
def paragraph16 : List String := ["ומ\"ש", "שלשה", "דכל", "חד", "וחד", "אמר", "ליה", "הנחתי", "לך", "מקום", "לגבות", "ממנו"]
def paragraph21 : List String := ["אי", "הכי"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16 ++ paragraph21
def context8ap4 : List String := ["וכן", "א\"ר", "חסדא", "כגון", "שהיתה", "לו", "עידית", "ומכרה"]
def context8ap9 : List String := ["רבינא", "אמר", "בדעולא", "פליגי", "דאמר", "עולא", "דבר", "תורה", "ב\"ח", "בזיבורית", "שנאמר", "(דברים", "כד,", "יא)", "בחוץ", "תעמוד", "והאיש", "אשר", "אתה", "נושה", "בו", "יוציא", "אליך", "את", "העבוט", "החוצה", "מה", "דרכו", "של", "אדם", "להוציא", "לחוץ", "פחות", "שבכלים", "ומה", "טעם", "אמרו", "ב\"ח", "בבינונית", "כדי", "שלא", "תנעול", "דלת", "בפני", "לוין"]
def context7bp20 : List String := ["היו", "לו", "עידית", "ובינונית", "וזיבורית", "נזקין", "בעידית", "ובעל", "חוב", "בבינונית", "וכתובת", "אשה", "בזיבורית", "עידית", "ובינונית", "נזקין", "בעידית", "ב\"ח", "וכתובת", "אשה", "בבינונית", "בינונית", "וזיבורית", "נזקין", "ובעל", "חוב", "בבינונית", "וכתובת", "אשה", "בזיבורית"]
def context8ap18 : List String := ["הכא", "במאי", "עסקינן", "כגון", "שלקח", "עידית", "באחרונה", "וכן", "אמר", "רב", "ששת", "כגון", "שלקח", "עידית", "באחרונה"]
def context8ap20 : List String := ["משום", "דאמר", "להו", "אי", "שתקיתו", "ושקליתו", "כדינייכו", "שקליתו", "ואי", "לא", "מהדרנא", "שטרא", "דזיבורית", "למריה", "ושקליתו", "כולכו", "מזיבורית"]
def context8bp1 : List String := ["בנזקין", "נמי", "נימא", "הכי"]
inductive Grade where
  | best | middle | poor
  deriving DecidableEq
def creditor (middleAllowed : Bool) := if middleAllowed then Grade.middle else .poor
def shares (top : Grade) (allowMiddle : Bool) := [top,creditor allowMiddle,Grade.poor]
def localRule (byEstate publicBest : Bool) := creditor (!(byEstate || publicBest))
def reach (amount latest prior : Nat) := amount - latest - prior
def buyerMayPointBack (soldInOrder assetsLeft : Bool) := soldInOrder && assetsLeft
def threaten (valid : Bool) (entitled : Grade) := if valid then Grade.poor else entitled
def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((context8ap4.drop 1).take 2 = ["א\"ר", "חסדא"]) else
  if p = «ravina-(i)» then decide ((context8ap9.drop 0).take 2 = ["רבינא", "אמר"]) else
  if p = «ulla» then decide ((context8ap9.drop 4).take 2 = ["דאמר", "עולא"]) else
  false

theorem grades  :
    ((words.drop 0).take 4 = ["עידית", "וזיבורית", "נזקין", "בעידית"] ∧
     (words.drop 14).take 6 = ["נזקין", "וב\"ח", "בבינונית", "וכתובת", "אשה", "בזיבורית"] ∧
     (words.drop 25).take 4 = ["תעשה", "בינונית", "שלו", "כעידית"]) ∧
    (((context7bp20.drop 21).take 9 = ["בינונית", "וזיבורית", "נזקין", "ובעל", "חוב", "בבינונית", "וכתובת", "אשה", "בזיבורית"]) ∧ (shares .best false = [.best,.poor,.poor] ∧ shares .middle true = [.middle,.middle,.poor] ∧ shares .middle true ≠ shares .middle false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem history (sold other : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 36).take 5 = ["כגון", "שהיתה", "לו", "עידית", "ומכרה"] ∧
     (words.drop 41).take 3 = ["וכן", "א\"ר", "חסדא"] ∧
     (words.drop 58).take 6 = ["ב\"ח", "וכתובת", "אשה", "בזיבורית", "קשיין", "אהדדי"] ∧
     (words.drop 72).take 6 = ["כאן", "שלא", "היתה", "לו", "עידית", "ומכרה"]) ∧
    (creditor sold ≠ creditor other ↔ sold ≠ other) := by
  refine ⟨by decide, ?_⟩
  cases sold <;> cases other <;> decide

theorem standard (b : Bool) :
    ((words.drop 91).take 5 = ["דשויא", "בינונית", "שלו", "כעידית", "דעלמא"] ∧
     (words.drop 115).take 9 = ["מ\"ס", "בשלו", "הן", "שמין", "ומ\"ס", "בשל", "עולם", "הן", "שמין"]) ∧
    (localRule true b ≠ localRule false b ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem enactment (e : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 130).take 4 = ["דבר", "תורה", "ב\"ח", "בזיבורית"] ∧
     (words.drop 163).take 6 = ["כדי", "שלא", "תנעול", "דלת", "בפני", "לוין"] ∧
     (words.drop 169).take 5 = ["מר", "אית", "ליה", "תקנתא", "דעולא"]) ∧
    ((shares .middle e)[0]? = some .middle ∧ (shares .middle e)[2]? = some .poor ∧ ((shares .middle e)[1]? = some .middle ↔ e = true)) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem successive (a l p : Nat) :
    ((words.drop 180).take 7 = ["מכר", "לאחד", "או", "לשלשה", "בני", "אדם", "כאחד"] ∧
     (words.drop 191).take 7 = ["בזה", "אחר", "זה", "כולן", "גובין", "מן", "האחרון"] ∧
     (words.drop 202).take 5 = ["אין", "לו", "גובה", "משלפני", "פניו"]) ∧
    (0 < reach a l p ↔ l+p < a) := by
  refine ⟨by decide, ?_⟩
  unfold reach; omega

theorem singleBuyer (remaining : Bool) :
    ((words.drop 207).take 4 = ["מכרן", "לאחד", "היכי", "דמי"] ∧
     (words.drop 226).take 3 = ["מכרן", "לאחד", "מיבעיא"] ∧
     (words.drop 229).take 5 = ["אלא", "פשיטא", "בזה", "אחר", "זה"] ∧
     (words.drop 241).take 5 = ["הנחתי", "לך", "מקום", "לגבות", "ממנו"]) ∧
    (buyerMayPointBack true remaining ≠ buyerMayPointBack false remaining ↔ remaining = true) := by
  refine ⟨by decide, ?_⟩
  cases remaining <;> decide

theorem threat  :
    ((words.drop 246).take 2 = ["אי", "הכי"]) ∧
    (((context8ap18.drop 7).take 8 = ["וכן", "אמר", "רב", "ששת", "כגון", "שלקח", "עידית", "באחרונה"] ∧ (context8ap20.drop 10).take 4 = ["מהדרנא", "שטרא", "דזיבורית", "למריה"] ∧ (context8bp1.drop 0).take 4 = ["בנזקין", "נמי", "נימא", "הכי"]) ∧ (threaten true .best = threaten true .middle ∧ threaten true .best ≠ threaten false .best)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LandGradesAndOrderOfCollection
