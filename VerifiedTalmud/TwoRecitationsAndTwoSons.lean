import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.TheShorterSequenceOfShavrirei
/-! 112a:4, 112a:5, 112a:9, 112a:12. Use the four names as interpreted in the aligned reading. The last two share the first three letters but differ at the fourth. The name Shafan belongs to this recitation. Compare the written sequence directly to Avodah Zarah 12b. Omitting just the second word reproduces that sequence. Retaining it gives exactly one fewer letter at each step. Scope the lookup to the two named pupils in these accounts. The first is explicitly identified as Akiva’s son. Here Shimon himself names Yoḥai as his father. Keep Akiva’s form of address separate from the kinship claim. In this source the teacher gives Shimon five instructions. -/
namespace Talmud.TwoRecitationsAndTwoSons
open Catalog

def paragraph4 : List String := ["ואי", "לא", "(נימא)", "הכי", "לול", "שפן", "אניגרון", "אנירדפין", "בין", "כוכבי", "יתיבנא", "בין", "בליעי", "שמיני", "אזילנא", "ואי", "לא", "אי", "איכא", "איניש", "בהדיה", "ניתעריה", "ולימא", "ליה", "פלניא", "בר", "פלנתא", "צחינא", "מיא", "והדר", "נישתי", "ואי", "לא", "מקרקש", "נכתמא", "אחצבא", "והדר", "נישתי", "ואי", "לא", "נישדי", "בה", "מידי", "והדר", "נישתי"]
def paragraph5 : List String := ["ת\"ר", "לא", "ישתה", "אדם", "מים", "לא", "מן", "הנהרות", "ולא", "מן", "האגמים", "בלילה", "ואם", "שתה", "דמו", "בראשו", "מפני", "הסכנה", "מאי", "סכנה", "סכנת", "שברירי", "ואי", "צחי", "מאי", "תקנתיה", "אי", "איכא", "איניש", "בהדיה", "לימא", "ליה", "פלניא", "בר", "פלנתא", "צחינא", "מיא", "ואי", "לא", "(נימא)", "איהו", "לנפשיה", "פלניא", "אמרה", "לי", "אימי", "איזדהר", "משברירי", "שברירי", "ברירי", "רירי", "ירי", "רי", "צחינא", "מיא", "בכסי", "חיורי:"]
def paragraph9 : List String := ["ת\"ר", "שבעה", "דברים", "צוה", "ר\"ע", "את", "רבי", "יהושע", "בנו", "בני", "אל", "תשב", "בגובהה", "של", "עיר", "ותשנה", "ואל", "תדור", "בעיר", "שראשיה", "תלמידי", "חכמים"]
def paragraph12 : List String := ["חמשה", "דברים", "צוה", "ר\"ע", "את", "רבי", "שמעון", "בן", "יוחי", "כשהיה", "חבוש", "בבית", "האסורין", "אמר", "לו", "רבי", "למדני", "תורה", "אמר", "איני", "מלמדך", "אמר", "לו", "אם", "אין", "אתה", "מלמדני", "אני", "אומר", "ליוחי", "אבא", "ומוסרך", "למלכות", "אמר", "לו", "בני", "יותר", "ממה", "שהעגל", "רוצה", "לינק", "פרה", "רוצה", "להניק", "אמר", "לו", "ומי", "בסכנה", "והלא", "עגל", "בסכנה"]
def words : List String := paragraph4 ++ paragraph5 ++ paragraph9 ++ paragraph12

def four := (paragraph4.drop 4).take 4
def forms := (paragraph5.drop 47).take 6
def sonOf (p : Person) : Option Person :=
  if p = «rabbi-yehoshua-b-r-akiva» then some «rabbi-akiva» else if p = «shimon-bar-yochai» then some «yohai-father-of-rabbi-shimon» else none
def instructionCount (p : Person) : Option Nat :=
  if p = «rabbi-yehoshua-b-r-akiva» then some 7 else if p = «shimon-bar-yochai» then some 5 else none

def inPassage (p : Person) : Bool :=
  if p = «lul-incantation» then decide ((words.drop 4).take 1 = ["לול"]) else
  if p = «shafan-incantation» then decide ((words.drop 5).take 1 = ["שפן"]) else
  if p = «anigron-incantation» then decide ((words.drop 6).take 1 = ["אניגרון"]) else
  if p = «anirdafin-incantation» then decide ((words.drop 7).take 1 = ["אנירדפין"]) else
  if p = «shavrirei» then decide ((words.drop 65).take 2 = ["סכנת", "שברירי"]) else
  if p = «rabbi-akiva» then decide ((words.drop 105).take 2 = ["צוה", "ר\"ע"]) else
  if p = «rabbi-yehoshua-b-r-akiva» then decide ((words.drop 108).take 3 = ["רבי", "יהושע", "בנו"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 129).take 4 = ["רבי", "שמעון", "בן", "יוחי"]) else
  if p = «yohai-father-of-rabbi-shimon» then decide ((words.drop 153).take 2 = ["ליוחי", "אבא"]) else
  false

theorem distinctNames :
    (inPassage «lul-incantation» = true ∧
     inPassage «shafan-incantation» = true ∧
     inPassage «anigron-incantation» = true ∧
     inPassage «anirdafin-incantation» = true ∧
     (words.drop 4).take 7 = ["לול", "שפן", "אניגרון", "אנירדפין", "בין", "כוכבי", "יתיבנא"]) ∧
    (four.Nodup ∧ four.length = 4 ∧ ("אניגרון".toList.take 3 = "אנירדפין".toList.take 3) ∧ ("אניגרון".toList.take 4 ≠ "אנירדפין".toList.take 4)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem uniformDrops :
    (inPassage «shavrirei» = true ∧
     (words.drop 65).take 2 = ["סכנת", "שברירי"] ∧
     (words.drop 92).take 6 = ["משברירי", "שברירי", "ברירי", "רירי", "ירי", "רי"]) ∧
    (forms.take 1 ++ forms.drop 2 = TheShorterSequenceOfShavrirei.recital ∧ forms[1]? = some "שברירי" ∧ TheShorterSequenceOfShavrirei.losesOne (forms.map String.toList) = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem sevenForHisSon (p : Person) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yehoshua-b-r-akiva» = true ∧
     (words.drop 103).take 8 = ["שבעה", "דברים", "צוה", "ר\"ע", "את", "רבי", "יהושע", "בנו"]) ∧
    ((instructionCount p = some 7 ↔ p = «rabbi-yehoshua-b-r-akiva») ∧ sonOf «rabbi-yehoshua-b-r-akiva» = some «rabbi-akiva») := by
  refine ⟨by decide, ?_⟩
  refine ⟨?_, by decide⟩
  unfold instructionCount
  split <;> simp_all

theorem fatherAndTeacher :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «yohai-father-of-rabbi-shimon» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 124).take 9 = ["חמשה", "דברים", "צוה", "ר\"ע", "את", "רבי", "שמעון", "בן", "יוחי"] ∧
     (words.drop 151).take 4 = ["אני", "אומר", "ליוחי", "אבא"] ∧
     (words.drop 157).take 3 = ["אמר", "לו", "בני"]) ∧
    (sonOf «shimon-bar-yochai» = some «yohai-father-of-rabbi-shimon» ∧ sonOf «shimon-bar-yochai» ≠ some «rabbi-akiva» ∧ instructionCount «shimon-bar-yochai» = some 5) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoRecitationsAndTwoSons
