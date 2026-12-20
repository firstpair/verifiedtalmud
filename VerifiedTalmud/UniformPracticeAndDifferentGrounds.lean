import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 71a:9, 71a:10, 71a:12, 71a:17. Compare the parallel measures concerning deceased women and men. Under the earlier practice the act could reveal a particular condition. Requiring it uniformly makes the observed action independent of that condition. Assume the volume condition and a single determinate time of detachment. Compare the first view with the following objections by Rabbi Yehuda and Rabbi Yosei. A separate rule about the source can supply the stain classification even after death. The rule concerning the source changes the first coordinate only after death. Keep the second coordinate fixed while varying it. For the uncertainty described by Rabbi Elazar son of Rabbi Yehuda, use the two possible locations in the Rabbis’ response. No single verdict can agree with both. -/
namespace Talmud.UniformPracticeAndDifferentGrounds
open Catalog

def paragraph9 : List String := ["בראשונה", "היו", "מטבילין", "על", "גבי", "זבין", "מתין", "והיו", "זבין", "חיין", "מתביישין", "התקינו", "שיהו", "מטבילין", "על", "גבי", "כל", "האנשים", "מפני", "כבודן", "של", "זבין", "חיים"]
def paragraph10 : List String := ["מתני׳", "האשה", "שמתה", "ויצאה", "ממנה", "רביעית", "דם", "מטמאה", "משום", "כתם", "ומטמאה", "באהל"]
def paragraph12 : List String := ["גמ׳", "מכלל", "דתנא", "קמא", "סבר", "אף", "על", "גב", "דנעקר", "דם", "משמתה", "מטמאה", "משום", "כתם"]
def paragraph17 : List String := ["וחכמים", "אומרים", "ברה\"י", "ספקו", "טמא", "ברה\"ר", "ספקו", "טהור"]
def context71ap8 : List String := ["אלא", "טעמא", "דב\"ש", "כדתניא", "בראשונה", "היו", "מטבילין", "כלים", "על", "גבי", "נדות", "מתות", "והיו", "נדות", "חיות", "מתביישות", "התקינו", "שיהו", "מטבילין", "על", "גבי", "כל", "הנשים", "מפני", "כבודן", "של", "נדות", "חיות"]
def context71ap11 : List String := ["רבי", "יהודה", "אומר", "אינה", "מטמאה", "משום", "כתם", "מפני", "שנעקר", "משמתה", "ומודה", "רבי", "יהודה", "ביושבת", "על", "משבר", "ומתה", "ויצאה", "ממנה", "רביעית", "דם", "שהיא", "מטמאה", "משום", "כתם", "אמר", "רבי", "יוסי", "לפיכך", "אינה", "מטמאה", "באהל"]
def context71ap13 : List String := ["אמר", "(רבי)", "זעירי", "מקור", "מקומו", "טמא", "איכא", "בינייהו"]
def context71ap16 : List String := ["דתניא", "איזהו", "דם", "תבוסה", "פירש", "ר\"א", "ברבי", "יהודה", "הרוג", "שיצא", "ממנו", "דם", "בין", "בחייו", "בין", "במותו", "ספק", "בחייו", "יצא", "ספק", "במותו", "יצא", "ספק", "בחייו", "ובמותו", "זהו", "דם", "תבוסה"]
def words : List String := paragraph9 ++ paragraph10 ++ paragraph12 ++ paragraph17

def publicAct (general condition : Bool) := general || condition
def grounds (beforeDeath sourceRule : Bool) := (beforeDeath || sourceRule,!beforeDeath)
def uncertain (privateDomain : Bool) := privateDomain

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((context71ap11.drop 0).take 3 = ["רבי", "יהודה", "אומר"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((context71ap11.drop 25).take 3 = ["אמר", "רבי", "יוסי"]) else
  if p = «zeiri» then decide ((context71ap13.drop 2).take 1 = ["זעירי"]) else
  if p = «rabbi-elazar-son-of-rabbi-yehuda-blood» then decide ((context71ap16.drop 5).take 3 = ["ר\"א", "ברבי", "יהודה"]) else
  false

theorem dignity (g : Bool) :
    ((context71ap8.drop 23).take 5 = ["מפני", "כבודן", "של", "נדות", "חיות"] ∧
     (words.drop 11).take 12 = ["התקינו", "שיהו", "מטבילין", "על", "גבי", "כל", "האנשים", "מפני", "כבודן", "של", "זבין", "חיים"]) ∧
    (publicAct g false = publicAct g true ↔ g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem bothGrounds (b s : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 28).take 7 = ["רביעית", "דם", "מטמאה", "משום", "כתם", "ומטמאה", "באהל"]) ∧
    (grounds b s = (true,true) ↔ b = false ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases s <;> decide

theorem source (b : Bool) :
    (inPassage «zeiri» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 40).take 9 = ["אף", "על", "גב", "דנעקר", "דם", "משמתה", "מטמאה", "משום", "כתם"]) ∧
    ((grounds b true).1 ≠ (grounds b false).1 ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem domain (v : Bool) :
    (inPassage «rabbi-elazar-son-of-rabbi-yehuda-blood» = true ∧
     (words.drop 51).take 6 = ["ברה\"י", "ספקו", "טמא", "ברה\"ר", "ספקו", "טהור"]) ∧
    (¬ (uncertain true = v ∧ uncertain false = v)) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.UniformPracticeAndDifferentGrounds
