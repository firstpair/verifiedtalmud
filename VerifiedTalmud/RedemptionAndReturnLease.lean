import VerifiedTalmud.Catalog
/-! 68a:1–2, 68a:9–10, 68a:11–12, 68a:13, 68a:14. Use the stated four dinars for the year. Even where produce exceeds this, statutory redemption and a private loan differ for apparent interest. Test for actual acquisition. Even assuming a lapse of time, a lease back cannot pass that test without title. Assume the recipient bears an assessed principal. The animal case adds a feed expense to the work required in the shop example. Assume a genuine share in the animals, subject to the stated rearing period. Absence of an advance treated as debt removes the special wage test. Use the occupation forgone. Model the idle rate as its wage less an agreed discount for relief from that task. -/
namespace Talmud.RedemptionAndReturnLease
open Catalog

def paragraph1 : List String := ["קא", "פריק", "לה", "בארבעה", "זוזי", "הכא", "נמי", "לא", "שנא"]
def paragraph2 : List String := ["ומאן", "דאסר", "אמר", "לך", "שדה", "אחוזה", "הקדש", "היא", "ורחמנא", "אוקמיה", "אפדיון", "הכא", "הלואה", "היא", "ומיחזי", "כרבית"]
def paragraph9 : List String := ["חכירי", "נרשאי", "דכתבי", "הכי", "משכן", "ליה", "פלניא", "ארעיה", "לפלניא", "והדר", "חכרה", "מיניה", "אימת", "קנאה", "דאקנייה", "נהליה"]
def paragraph10 : List String := ["והאידנא", "דקא", "כתבי", "הכי", "קנינא", "מיניה", "ושהינא", "כמה", "עידני", "והדר", "חכרה", "כדי", "שלא", "תנעול", "דלת", "בפני", "לווין", "שפיר", "דמי", "ולאו", "מלתא", "היא:"]
def paragraph11 : List String := ["מתני׳", "אין", "מושיבין", "חנוני", "למחצית", "שכר", "ולא", "יתן", "מעות", "ליקח", "בהן", "פירות", "למחצית", "שכר", "אלא", "אם", "כן", "נותן", "לו", "שכרו", "כפועל"]
def paragraph12 : List String := ["אין", "מושיבין", "תרנגולין", "למחצה", "ואין", "שמין", "עגלין", "וסייחין", "למחצה", "אלא", "אם", "כן", "נותן", "לו", "שכר", "עמלו", "ומזונו"]
def paragraph13 : List String := ["אבל", "מקבלין", "עגלין", "וסייחין", "למחצה", "ומגדלין", "אותן", "עד", "שיהו", "משולשין", "וחמור", "עד", "שתהא", "טוענת:"]
def paragraph14 : List String := ["גמ׳", "תנא", "כפועל", "בטל", "מאי", "כפועל", "בטל"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14
def context67bp13 : List String := ["אמר", "מר", "זוטרא", "מאי", "טעמא", "דמאן", "דאכיל", "בנכייתא", "מידי", "דהוה", "אשדה", "אחוזה", "שדה", "אחוזה", "לאו", "אע\"ג", "דקא", "אכיל", "פירי", "טובא", "אמר", "רחמנא"]
def context68ap5 : List String := ["אמר", "רבא", "לית", "הלכתא", "לא", "כטרשי", "פפונאי", "ולא", "כשטרי", "מחוזנאי", "ולא", "כחכירי", "נרשאי"]
def context68bp1 : List String := ["אמר", "אביי", "כפועל", "בטל", "של", "אותה", "מלאכה", "דבטל", "מינה"]
def redemption (years : Nat) := 4 * years
def suspect (loan excess : Bool) := loan && excess
def lease (acquired interval : Bool) := acquired && interval
def compensation (valued feeding paid fed : Bool) := !valued || (paid && (!feeding || fed))
def allowance (usual other : Nat) := usual - other
def inPassage (p : Person) : Bool :=
  if p = «mar-zutra» then decide ((context67bp13.drop 0).take 3 = ["אמר", "מר", "זוטרא"]) else
  if p = «rava» then decide ((context68ap5.drop 0).take 4 = ["אמר", "רבא", "לית", "הלכתא"]) else
  if p = «abaye» then decide ((context68bp1.drop 0).take 9 = ["אמר", "אביי", "כפועל", "בטל", "של", "אותה", "מלאכה", "דבטל", "מינה"]) else
  false

theorem fixedRate  :
    (inPassage «mar-zutra» = true ∧
     (words.drop 3).take 2 = ["בארבעה", "זוזי"] ∧
     (words.drop 20).take 5 = ["הכא", "הלואה", "היא", "ומיחזי", "כרבית"]) ∧
    (redemption 1 = 4 ∧ suspect false true ≠ suspect true true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem leaseBack (waited : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 37).take 4 = ["אימת", "קנאה", "דאקנייה", "נהליה"] ∧
     (words.drop 60).take 3 = ["ולאו", "מלתא", "היא:"]) ∧
    (lease false waited = false) := by
  refine ⟨by decide, ?_⟩
  cases waited <;> decide

theorem workAndFeed  :
    ((words.drop 82).take 2 = ["שכרו", "כפועל"] ∧
     (words.drop 98).take 3 = ["שכר", "עמלו", "ומזונו"]) ∧
    (compensation true false true false = true ∧ compensation true true true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem unvalued (paid fed : Bool) :
    ((words.drop 101).take 5 = ["אבל", "מקבלין", "עגלין", "וסייחין", "למחצה"]) ∧
    (compensation false true paid fed = true) := by
  refine ⟨by decide, ?_⟩
  cases paid <;> cases fed <;> decide

theorem idleWorker (wage discount : Nat) :
    (inPassage «abaye» = true ∧
     (words.drop 117).take 5 = ["כפועל", "בטל", "מאי", "כפועל", "בטל"]) ∧
    (discount ≤ wage → allowance wage discount + discount = wage) := by
  refine ⟨by decide, ?_⟩
  simp [allowance] <;> omega

end Talmud.RedemptionAndReturnLease
