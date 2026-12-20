import VerifiedTalmud.Catalog
/-! 95a:10, 95a:11–12, 95a:13–14. In Rav Dimi’s report dispute concerns bread already removed from the table. One construction preserves what was not taken out. Leave the two views unassigned between Rabbi Yoḥanan and Rabbi Yehoshua ben Levi. Treat each phrase as an available source and require one for the standards. If the camp of the Levites supplies that proof, it is possible to reserve the first phrase for the tent. A single literalness test gives the same answer for bread and other sacred items. Ravin instead differentiates the bread on the table from bread removed without assigning opposing rulings. -/
namespace Talmud.TheBreadDuringTravel
open Catalog

def paragraph10 : List String := ["ואידך", "נמי", "הכתיב", "כאשר", "יחנו", "כן", "יסעו", "לאידך", "גיסא", "מה", "בחנייתו", "כי", "לא", "מפיק", "ליה", "לא", "מיפסיל", "אף", "בנסיעתו", "כי", "לא", "מפיק", "ליה", "לא", "מיפסיל"]
def paragraph11 : List String := ["ואידך", "נמי", "הא", "כתיב", "ונסע", "אהל", "מועד", "ההוא", "לדגלים", "הוא", "דאתא"]
def paragraph12 : List String := ["ואידך", "(במדבר", "ב,", "יז)", "ממחנה", "הלוים", "בתוך", "המחנות", "נפקא"]
def paragraph13 : List String := ["מיתיבי", "בשעת", "סילוק", "מסעות", "קדשים", "נפסלין", "ביוצא", "וזבין", "ומצורעין", "משתלחין", "חוץ", "למחיצתן", "מאי", "לאו", "אפילו", "לחם", "הפנים", "לא", "בר", "מלחם", "הפנים"]
def paragraph14 : List String := ["מה", "נפשך", "אי", "אהל", "מועד", "דוקא", "הוא", "אפילו", "קדשים", "נמי", "אי", "אהל", "מועד", "לאו", "דוקא", "הוא", "אפילו", "לחם", "הפנים", "נמי"]
def context95ap7 : List String := ["ואידך", "נמי", "הא", "כתיב", "ולחם", "התמיד", "עליו", "יהיה", "אלא", "כי", "אתא", "רב", "דימי", "אמר", "במסודר", "דכולי", "עלמא", "לא", "פליגי", "אלא", "כי", "פליגי", "במסולק"]
def context95ap3 : List String := ["איבעיא", "להו", "לחם", "הפנים", "נפסל", "במסעות", "או", "אינו", "נפסל", "במסעות", "רבי", "יוחנן", "ורבי", "יהושע", "בן", "לוי", "חד", "אמר", "נפסל", "וחד", "אמר", "אינו", "נפסל"]
def context95ap15 : List String := ["אלא", "כי", "אתא", "רבין", "אמר", "מר", "אמר", "במסודר", "ומר", "אמר", "במסולק", "ולא", "פליגי"]
def words : List String := paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14

def canRemain (stillOnTable removedValid : Bool) := stillOnTable || removedValid
def tentForBoth (literal : Bool) := (literal, literal)

def inPassage (p : Person) : Bool :=
  if p = «rav-dimi» then decide ((context95ap7.drop 9).take 4 = ["כי", "אתא", "רב", "דימי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context95ap3.drop 10).take 2 = ["רבי", "יוחנן"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((context95ap3.drop 12).take 4 = ["ורבי", "יהושע", "בן", "לוי"]) else
  if p = «ravin» then decide ((context95ap15.drop 1).take 3 = ["כי", "אתא", "רבין"]) else
  false

theorem movement (a : Bool) :
    (inPassage «rav-dimi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 9).take 8 = ["מה", "בחנייתו", "כי", "לא", "מפיק", "ליה", "לא", "מיפסיל"]) ∧
    (canRemain a true ≠ canRemain a false ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem standards (first levites : Bool) :
    ((words.drop 32).take 4 = ["ההוא", "לדגלים", "הוא", "דאתא"] ∧
     (words.drop 40).take 5 = ["ממחנה", "הלוים", "בתוך", "המחנות", "נפקא"]) ∧
    (((first || levites) && !first) = true ↔ first = false ∧ levites = true) := by
  refine ⟨by decide, ?_⟩
  cases first <;> cases levites <;> decide

theorem exceptionalBread (l : Bool) :
    (inPassage «ravin» = true ∧
     (context95ap15.drop 5).take 8 = ["מר", "אמר", "במסודר", "ומר", "אמר", "במסולק", "ולא", "פליגי"] ∧
     (words.drop 57).take 9 = ["מאי", "לאו", "אפילו", "לחם", "הפנים", "לא", "בר", "מלחם", "הפנים"] ∧
     (words.drop 73).take 3 = ["אפילו", "קדשים", "נמי"]) ∧
    (tentForBoth l ≠ (true,false) ∧ canRemain true false ≠ canRemain false false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.TheBreadDuringTravel
