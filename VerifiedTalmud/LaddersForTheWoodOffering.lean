import VerifiedTalmud.Catalog
/-! 28a:10–12. That Israel not bring wood for the altar pyre, with guards on the roads as Jeroboam son of Nebat had set against pilgrims; the flags mark the decree and a disguise. They carried ladders, saying they were going to take pigeons from a cote, then dismantled the ladders and brought the wood to Jerusalem; the disguise defeats the decree. -/
namespace Talmud.LaddersForTheWoodOffering
open Catalog

def paragraph10 : List String := ["תנא", "הן", "הן", "בני", "סלמאי", "הנתופתי", "ת\"ר", "מה", "הן", "בני", "סלמאי", "הנתופתי", "אמרו", "פעם", "אחת", "גזרה", "המלכות", "גזירה", "על", "ישראל", "שלא", "יביאו", "עצים", "למערכה", "והושיבו", "פרוזדאות", "על", "הדרכים", "כדרך", "שהושיב", "ירבעם", "בן", "נבט", "על", "הדרכים", "שלא", "יעלו", "ישראל", "לרגל"]
def paragraph11 : List String := ["מה", "עשו", "יראי", "חטא", "שבאותו", "הדור", "הביאו", "גזיריהן", "ועשו", "סולמות", "והניחו", "על", "כתפיהם", "והלכו", "להם", "כיון", "שהגיעו", "אצלן", "אמרו", "להם", "להיכן", "אתם", "הולכין", "אמרו", "להם", "להביא", "גוזלות", "משובך", "שלפנינו", "ובסולמות", "שעל", "כתפינו", "כיון", "שעברו", "מהן", "פירקום", "והביאום", "והעלום", "לירושלים"]
def paragraph12 : List String := ["ועליהם", "ועל", "כיוצא", "בהם", "הוא", "אומר", "(משלי", "י,", "ז)", "זכר", "צדיק", "לברכה", "ועל", "ירבעם", "בן", "נבט", "וחבריו", "נאמר", "ושם", "רשעים", "ירקב:"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev woodArrives (decree disguised : Bool) : Bool := !decree || disguised

def inPassage (p : Person) : Bool :=
  if p = «yerovam-(son-of-nebat)» then decide ((words.drop 29).take 4 = ["שהושיב", "ירבעם", "בן", "נבט"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «yerovam-(son-of-nebat)» = true ∧
     (words.drop 20).take 4 = ["שלא", "יביאו", "עצים", "למערכה"]) ∧
    (woodArrives true false = false ∧ woodArrives false d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Bool) :
    (inPassage «yerovam-(son-of-nebat)» = true ∧
     (words.drop 68).take 3 = ["ובסולמות", "שעל", "כתפינו"]) ∧
    (woodArrives true true = true ∧ woodArrives d true = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.LaddersForTheWoodOffering
