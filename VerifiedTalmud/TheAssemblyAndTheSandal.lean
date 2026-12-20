import VerifiedTalmud.Catalog
/-! 60a:8, 60a:13. Record cave versus synagogue and sound versus a visible sign, in the order Shmuel, Rabbi Elai and Rami bar Yeḥezkel. Each single test leaves a pair, while the combinations separate the accounts. The continuation adds a Festival and tests a public fast. Of gatherings with the common risk, the stated analogy selects days with a prohibition on labor. -/
namespace Talmud.TheAssemblyAndTheSandal
open Catalog

def paragraph8 : List String := ["גמ׳", "סנדל", "המסומר", "מאי", "טעמא"]
def paragraph13 : List String := ["באותה", "שעה", "אמרו", "אל", "יצא", "אדם", "בסנדל", "המסומר", "אי", "הכי", "בחול", "נמי", "ליתסר", "מעשה", "כי", "הוה", "בשבת", "הוה", "ביום", "טוב", "לישתרי", "אלמה", "תנן"]
def context60ap9 : List String := ["אמר", "שמואל", "שלפי", "הגזרה", "היו", "והיו", "נחבאין", "במערה", "ואמרו", "הנכנס", "יכנס", "והיוצא", "אל", "יצא"]
def context60ap11 : List String := ["רבי", "אילעאי", "בן", "אלעזר", "אומר", "במערה", "היו", "יושבין", "ושמעו", "קול", "מעל", "גבי", "המערה", "כסבורין", "היו", "שבאו", "עליהם", "אויבים", "דחקו", "זה", "בזה", "והרגו", "זה", "את", "זה", "יותר", "ממה", "שהרגו", "בהן", "אויבים"]
def context60ap12 : List String := ["רמי", "בר", "יחזקאל", "אמר", "בבהכ\"נ", "היו", "יושבין", "ושמעו", "קול", "מאחורי", "בהכ\"נ", "כסבורין", "היו", "שבאו", "עליהם", "אויבים", "דחקו", "זה", "בזה", "והרגו", "זה", "את", "זה", "יותר", "ממה", "שהרגו", "בהן", "אויבים"]
def context60ap10 : List String := ["נהפך", "סנדלו", "של", "אחד", "מהן", "כסבורין", "הם", "אחד", "מהן", "יצא", "וראוהו", "אויבים", "ועכשיו", "באין", "עליהן", "דחקו", "זה", "בזה", "והרגו", "זה", "את", "זה", "יותר", "ממה", "שהרגו", "בהם", "אויבים"]
def context60bp1 : List String := ["(משלחין", "כלים", "בי\"ט", "בין", "תפורין", "בין", "שאינן", "תפורין)", "אבל", "לא", "סנדל", "המסומר", "ולא", "מנעל", "שאינו", "תפור", "(בי\"ט)"]
def context60bp2 : List String := ["בשבת", "מ\"ט", "דאיכא", "כינופיא", "בי\"ט", "נמי", "איכא", "כינופיא", "תענית", "צבור", "איכא", "כינופיא", "ליתסר", "מעשה", "כי", "הוה", "בכינופיא", "דאיסורא", "הכא", "כינופיא", "דהתירא", "הוה"]
def words : List String := paragraph8 ++ paragraph13

def dangerAccounts := [(true,false), (true,true), (false,true)]
def analogous (gather laborBarred : Bool) := gather && laborBarred

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((context60ap9.drop 0).take 2 = ["אמר", "שמואל"]) else
  if p = «rabbi-ilai-(i)» then decide ((context60ap11.drop 0).take 4 = ["רבי", "אילעאי", "בן", "אלעזר"]) else
  if p = «rami-b-yechezkel» then decide ((context60ap12.drop 0).take 4 = ["רמי", "בר", "יחזקאל", "אמר"]) else
  false

theorem commonCircumstance :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-ilai-(i)» = true ∧
     inPassage «rami-b-yechezkel» = true ∧
     (context60ap10.drop 0).take 5 = ["נהפך", "סנדלו", "של", "אחד", "מהן"] ∧
     (context60ap11.drop 8).take 5 = ["ושמעו", "קול", "מעל", "גבי", "המערה"] ∧
     (context60ap12.drop 7).take 4 = ["ושמעו", "קול", "מאחורי", "בהכ\"נ"] ∧
     (words.drop 1).take 4 = ["סנדל", "המסומר", "מאי", "טעמא"]) ∧
    (dangerAccounts.Nodup ∧ (dangerAccounts.filter Prod.fst).length = 2 ∧ (dangerAccounts.filter Prod.snd).length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem whichGatherings (g r : Bool) :
    ((context60bp1.drop 8).take 4 = ["אבל", "לא", "סנדל", "המסומר"] ∧
     (context60bp2.drop 13).take 5 = ["מעשה", "כי", "הוה", "בכינופיא", "דאיסורא"] ∧
     (words.drop 13).take 5 = ["אי", "הכי", "בחול", "נמי", "ליתסר"] ∧
     (words.drop 18).take 10 = ["מעשה", "כי", "הוה", "בשבת", "הוה", "ביום", "טוב", "לישתרי", "אלמה", "תנן"]) ∧
    (analogous g r ≠ g ↔ g = true ∧ r = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases r <;> decide

end Talmud.TheAssemblyAndTheSandal
