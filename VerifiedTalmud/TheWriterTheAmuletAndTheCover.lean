import VerifiedTalmud.Catalog
/-! 61b:1, 61b:2–3, 61b:6–8, 61b:9–11. Compare ordinary authorized wearing with the added factor of attaching to a bracelet or ring and going out publicly. Restrict to Rav Pappa’s three determinate examples involving three patients. Count items and successes of one item separately. Leave his one-patient dilemma open. Represent rescue from fire, interment of a written name and entry into a privy by separate coordinates. The first two constraints alone allow opposite answers for entry. Rabbi Oshaya’s restriction leaves the written, nonemergency case exposed to the removal concern. The next answer adds a leather covering. This models the proposed distinction at this stage. -/
namespace Talmud.TheWriterTheAmuletAndTheCover
open Catalog

def paragraph1 : List String := ["בשיר", "ובטבעת", "ויצא", "בו", "ברשות", "הרבים", "משום", "מראית", "העין"]
def paragraph2 : List String := ["והתניא", "איזהו", "קמיע", "מומחה", "כל", "שריפא", "ג'", "בני", "אדם", "כאחד"]
def paragraph3 : List String := ["לא", "קשיא", "הא", "למחויי", "גברא", "הא", "למחויי", "קמיעא"]
def paragraph6 : List String := ["איבעיא", "להו", "קמיעין", "יש", ".", "בהן", "משום", "קדושה", "או", "דילמא", "אין", "בהן", "משום", "קדושה", "למאי", "הילכתא", "אילימא", "לאצולינהו", "מפני", "הדליקה", "ת\"ש", "הברכות", "והקמיעין", "אע\"פ", "שיש", "בהן", "אותיות", "ומענינות", "הרבה", "שבתורה", "אין", "מצילין", "אותן", "מפני", "הדליקה", "ונשרפים", "במקומן"]
def paragraph7 : List String := ["אלא", "לענין", "גניזה", "ת\"ש", "*", "היה", "כתוב", "על", "ידות", "הכלים", "ועל", "כרעי", "המטה", "יגוד", "ויגנזנו"]
def paragraph8 : List String := ["אלא", "ליכנס", "בהן", "בבית", "הכסא", "מאי", "יש", "בהן", "קדושה", "ואסיר", "או", "דילמא", "אין", "בהן", "קדושה", "ושרי", "ת\"ש", "ולא", "בקמיע", "בזמן", "שאינו", "מן", "המומחה", "הא", "מן", "המומחה", "נפיק"]
def paragraph9 : List String := ["ואי", "אמרת", "קמיעין", "יש", "בהן", "משום", "קדושה", "זמנין", "דמיצטריך", "לבית", "הכסא", "ואתי", "לאיתויינהו", "ד'", "אמות", "ברה\"ר", "הכא", "במאי", "עסקינן", "בקמיע", "של", "עיקרין"]
def paragraph10 : List String := ["והתניא", "אחד", "קמיע", "של", "כתב", "ואחד", "קמיע", "של", "עיקרין", "אלא", "הכא", "במאי", "עסקינן", "בחולה", "שיש", "בו", "סכנה", "והתניא", "אחד", "חולה", "שיש", "בו", "סכנה", "ואחד", "חולה", "שאין", "בו", "סכנה"]
def paragraph11 : List String := ["אלא", "כיון", "דמסי", "אף", "על", "גב", "דנקיט", "ליה", "בידיה", "נמי", "שפיר", "דמי"]
def context61ap18 : List String := ["וקושר", "ומתיר", "אפילו", "ברה\"ר", "ובלבד", "שלא", "יקשרנו"]
def context61bp4 : List String := ["אמר", "רב", "פפא", "פשיטא", "לי", "תלת", "קמיע", "לתלת", "גברי", "תלתא", "תלתא", "זימני", "איתמחי", "גברא", "ואתמחי", "קמיע", "תלתא", "קמיע", "לתלתא", "גברי", "חד", "חד", "זימנא", "גברא", "איתמחי", "קמיעא", "לא", "איתמחי", "חד", "קמיע", "לתלתא", "גברי", "קמיעא", "איתמחי", "גברא", "לא", "איתמחי"]
def context62ap1 : List String := ["והתניא", "רבי", "אושעיא", "אומר", "ובלבד", "שלא", "יאחזנו", "בידו", "ויעבירנו", "ארבע", "אמות", "ברשות", "הרבים"]
def context62ap2 : List String := ["[אלא]", "הכא", "במאי", "עסקינן", "במחופה", "עור"]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11

def expertise (items repeats : Nat) := (decide (3 ≤ items), decide (3 ≤ repeats))
def carryRisk (written danger covered : Bool) := written && !danger && !covered

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((context61bp4.drop 0).take 3 = ["אמר", "רב", "פפא"]) else
  if p = «rabbi-oshaya» then decide ((context62ap1.drop 1).take 3 = ["רבי", "אושעיא", "אומר"]) else
  false

theorem appearance (wear ornament outside : Bool) :
    ((context61ap18.drop 4).take 3 = ["ובלבד", "שלא", "יקשרנו"] ∧
     (words.drop 0).take 9 = ["בשיר", "ובטבעת", "ויצא", "בו", "ברשות", "הרבים", "משום", "מראית", "העין"]) ∧
    ((wear && !(ornament && outside)) ≠ wear ↔ wear = true ∧ ornament = true ∧ outside = true) := by
  refine ⟨by decide, ?_⟩
  cases wear <;> cases ornament <;> cases outside <;> decide

theorem independentFindings :
    (inPassage «rav-pappa» = true ∧
     (context61bp4.drop 23).take 5 = ["גברא", "איתמחי", "קמיעא", "לא", "איתמחי"] ∧
     (context61bp4.drop 32).take 5 = ["קמיעא", "איתמחי", "גברא", "לא", "איתמחי"] ∧
     (words.drop 13).take 6 = ["כל", "שריפא", "ג'", "בני", "אדם", "כאחד"] ∧
     (words.drop 21).take 6 = ["הא", "למחויי", "גברא", "הא", "למחויי", "קמיעא"]) ∧
    ([expertise 3 3, expertise 3 1, expertise 1 3] = [(true,true),(true,false),(false,true)]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem independenceOfQuestions (b : Bool) :
    ((words.drop 57).take 5 = ["אין", "מצילין", "אותן", "מפני", "הדליקה"] ∧
     (words.drop 77).take 2 = ["יגוד", "ויגנזנו"] ∧
     (words.drop 79).take 6 = ["אלא", "ליכנס", "בהן", "בבית", "הכסא", "מאי"]) ∧
    ((false,true,b) ≠ (false,true,!b) ∧ (false,true,b).2.1 = (false,true,!b).2.1) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem remainingCountercase (w d : Bool) :
    (inPassage «rabbi-oshaya» = true ∧
     (context62ap1.drop 4).take 9 = ["ובלבד", "שלא", "יאחזנו", "בידו", "ויעבירנו", "ארבע", "אמות", "ברשות", "הרבים"] ∧
     (context62ap2.drop 1).take 5 = ["הכא", "במאי", "עסקינן", "במחופה", "עור"] ∧
     (words.drop 122).take 6 = ["הכא", "במאי", "עסקינן", "בקמיע", "של", "עיקרין"] ∧
     (words.drop 151).take 5 = ["ואחד", "חולה", "שאין", "בו", "סכנה"] ∧
     (words.drop 162).take 6 = ["דנקיט", "ליה", "בידיה", "נמי", "שפיר", "דמי"]) ∧
    (carryRisk w d false ≠ carryRisk w d true ↔ w = true ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases d <;> decide

end Talmud.TheWriterTheAmuletAndTheCover
