import VerifiedTalmud.Catalog
/-! 10:7:8. Compare the reported numerical ages only. The passage conditions the last number on a particular identification of the two Calebs. -/
namespace Talmud.AhazHaranCaleb
open Catalog

def frame : List String := ["רִבִּי", "יוּדָה", "בַּר", "פָּזִי", "בְשֵׁם", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי.", "מֵאָחָז", "לָמַד", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "יוּדָה.", "דְּתַנֵּי."]
def words : List String := ["אָחָז", "הוֹלִיד", "בֶּן", "תֵּשַׁע", "וְהָרָן", "בֶּן", "שֵׁשׁ", "וְכָלֵב", "בֶּן", "עֶשֶׂר.", "כְּמָאן", "דָּמַר.", "הוּא", "כָּלֵב", "בֶּן", "חֶצְרוֹן", "הוּא", "כָּלֵב", "בֶּן", "יְפוּנֶּה."]

def numeral (s : Option String) : Nat :=
  if s = some "תֵּשַׁע" then 9 else if s = some "שֵׁשׁ" then 6 else if s = some "עֶשֶׂר." then 10 else 0
def reported (merge : Bool) (p : Person) : Option Nat :=
  if p = «ahaz» then some (numeral words[3]?) else
  if p = «haran» then some (numeral words[6]?) else
  if merge ∧ (p = «caleb» ∨ p = «caleb-b-hesron») then some (numeral words[9]?) else none
theorem three : reported true «ahaz» = some 9 ∧ reported true «haran» = some 6 ∧
    reported true «caleb» = some 10 ∧ reported true «caleb-b-hesron» = some 10 := by decide
theorem conditional (p : Person) :
    reported false p ≠ reported true p ↔ p = «caleb» ∨ p = «caleb-b-hesron» := by
  have h : «caleb» ≠ «ahaz» := by decide
  have i : «caleb-b-hesron» ≠ «ahaz» := by decide
  have j : «caleb» ≠ «haran» := by decide
  have k : «caleb-b-hesron» ≠ «haran» := by decide
  simp [reported]; grind
theorem gaps : (reported true «caleb»).getD 0 - (reported true «ahaz»).getD 0 = 1 ∧
    (reported true «ahaz»).getD 0 - (reported true «haran»).getD 0 = 3 := by decide
def transmit (x : List String) :=
  if x[3]? = some "פָּזִי" ∧ x[8]? = some "לֵוִי." ∧ x[12]? = some "יוֹסֵי" ∧ x[14]? = some "יוּדָה." then
    [«rabbi-yehudah-b-pazi»,«rabbi-yehoshua-b-levi»,«rabbi-yose-b-yehudah»] else []
theorem chain : transmit frame = [«rabbi-yehudah-b-pazi»,«rabbi-yehoshua-b-levi»,«rabbi-yose-b-yehudah»] ∧ frame[3]? = some "פָּזִי" ∧ frame[8]? = some "לֵוִי." ∧
    frame[9]? = some "מֵאָחָז" ∧ reported false «ahaz» = some 9 := by decide

end Talmud.AhazHaranCaleb
