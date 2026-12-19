import VerifiedTalmud.Catalog
/-! 79a:3–4, 79a:11, 79a:14–15. Assume a qualifying theft. Slaughter by another and transfer by consecration are two separate routes to the enhanced assessment illustrated by sale. In the debate over Ameimar’s question, treating both clauses as theft changes only the place. Rav Ashi challenges the need for repetition because that change leaves liability the same. The baraita supports Rabbi Elazar on drawing into custody. For its further reference to acquisition by deed, Rav Ḥisda limits rental to land rather than movable goods. -/
namespace Talmud.AgencyAndTransferByDrawing
open Catalog

def paragraph3 : List String := ["מאי", "טעמא", "וטבחו", "ומכרו", "מה", "מכירה", "דלא", "אפשר", "דלאו", "על", "ידי", "אחר", "אף", "טביחה", "ע\"י", "אחר", "מחייב"]
def paragraph4 : List String := ["ואשמעינן", "סיפא", "גנב", "והקדיש", "מה", "לי", "מכרו", "להדיוט", "מה", "לי", "מכרו", "לשמים:"]
def paragraph11 : List String := ["הא", "תנא", "ליה", "רישא", "תנא", "גנב", "שגנב", "מבית", "הבעלים", "ותנא", "גנב", "שגנב", "מבית", "שומר"]
def paragraph14 : List String := ["תניא", "נמי", "הכי", "כדרך", "שתיקנו", "משיכה", "בלקוחות", "כך", "תיקנו", "משיכה", "בשומרין", "וכשם", "שהקרקע", "נקנית", "בכסף", "בשטר", "ובחזקה", "כך", "שכירות", "נקנית", "בכסף", "בשטר", "ובחזקה"]
def paragraph15 : List String := ["שכירות", "דמאי", "אילימא"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph11 ++ paragraph14 ++ paragraph15
def context79ap8 : List String := ["גמ׳", "בעי", "אמימר", "תיקנו", "משיכה", "בשומרים", "או", "לא"]
def context79ap9 : List String := ["אמר", "רב", "יימר", "ת\"ש", "נתנו", "לבכורות", "בנו", "או", "לבעל", "חובו", "לשומר", "חנם", "ולשואל", "לנושא", "שכר", "ולשוכר", "היה", "מושכו", "ויוצא", "ומת", "ברשות", "הבעלים", "פטור", "מאי", "לאו", "שומר", "וש\"מ", "תיקנו", "משיכה", "בשומרין"]
def context79ap12 : List String := ["אמר", "ליה", "רב", "אשי", "לא", "תדחייה", "מה", "לי", "גנב", "שגנב", "מבית", "שומר", "מה", "לי", "גנב", "שגנב", "מבית", "בעלים"]
def context79ap13 : List String := ["אלא", "לאו", "שומר", "וש\"מ", "תיקנו", "משיכה", "בשומרין", "ש\"מ", "איתמר", "נמי", "אמר", "ר'", "אלעזר", "כדרך", "שתיקנו", "משיכה", "בלקוחות", "כך", "תיקנו", "משיכה", "בשומרין"]
def context79bp1 : List String := ["שכירות", "דמטלטלין", "מטלטלי", "בני", "שטרא", "נינהו", "אמר", "רב", "חסדא", "שכירות", "דקרקע:"]
def aggravated (sold agentSlaughter dedicated : Bool) := sold || agentSlaughter || dedicated
def theft (owner keeper : Bool) := owner || keeper
def deed (land lease : Bool) := land && lease
def inPassage (p : Person) : Bool :=
  if p = «amemar» then decide ((context79ap8.drop 1).take 2 = ["בעי", "אמימר"]) else
  if p = «rav-yeimar» then decide ((context79ap9.drop 0).take 3 = ["אמר", "רב", "יימר"]) else
  if p = «rav-ashi» then decide ((context79ap12.drop 0).take 4 = ["אמר", "ליה", "רב", "אשי"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((context79ap13.drop 10).take 3 = ["אמר", "ר'", "אלעזר"]) else
  if p = «rav-chisda» then decide ((context79bp1.drop 6).take 5 = ["אמר", "רב", "חסדא", "שכירות", "דקרקע:"]) else
  false

theorem twoExtensions  :
    ((words.drop 12).take 5 = ["אף", "טביחה", "ע\"י", "אחר", "מחייב"] ∧
     (words.drop 25).take 4 = ["מה", "לי", "מכרו", "לשמים:"]) ∧
    (aggravated false true false = aggravated true false false ∧ aggravated false false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem secondTheft  :
    (inPassage «amemar» = true ∧
     inPassage «rav-yeimar» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 38).take 5 = ["ותנא", "גנב", "שגנב", "מבית", "שומר"]) ∧
    (theft true false = theft false true ∧ theft true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem rental  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 46).take 4 = ["כדרך", "שתיקנו", "משיכה", "בלקוחות"] ∧
     (words.drop 66).take 3 = ["שכירות", "דמאי", "אילימא"]) ∧
    (deed true true = true ∧ deed false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AgencyAndTransferByDrawing
