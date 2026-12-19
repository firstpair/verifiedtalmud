import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 3b:8. Model the sequence in the account of Yosei ben Dormasqit and the Rabbi Elazar named in Lod. The two tests distinguish carrying out the command from the later reversal. The verse accompanies Rabbi Elazar’s tears here. Restoration is narrated separately at 3b:11. Equal visible states at the beginning and end leave the history distinct. -/
namespace Talmud.YoseiAndTheWordsOfElazarInLod
open Catalog

def words : List String := ["אמר", "לו", "יוסי", "פשוט", "ידיך", "וקבל", "עיניך", "פשט", "ידיו", "וקבל", "עיניו", "בכה", "ר'", "אלעזר", "ואמר", "(תהלים", "כה,", "יד)", "סוד", "ה'", "ליראיו", "ובריתו", "להודיעם"]

def context3bp6 : List String := ["ולימרו", "ליה", "בהדיא", "משום", "מעשה", "שהיה", "דתניא", "מעשה", "בר'", "יוסי", "בן", "דורמסקית", "שהלך", "להקביל", "פני", "ר'", "אלעזר", "בלוד", "אמר", "לו", "מה", "חידוש", "היה", "בבהמ\"ד", "היום"]
def context3bp11 : List String := ["תנא", "לאחר", "שנתיישבה", "דעתו", "אמר", "יהי", "רצון", "שיחזרו", "עיני", "יוסי", "למקומן", "וחזרו"]
inductive Stage where
  | initial | caught | restored
  deriving DecidableEq
def sightInPlace (st : Stage) := st != .caught
def occurred (st : Stage) := st != .initial
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-dormasqit» then decide ((context3bp6.drop 8).take 4 = ["בר'", "יוסי", "בן", "דורמסקית"]) else
  if p = «rabbi-elazar-lod-dormasqit» then decide ((context3bp6.drop 15).take 3 = ["ר'", "אלעזר", "בלוד"]) else
  false

theorem textualCase (st : Stage) :
    (inPassage «rabbi-yose-b-dormasqit» = true ∧
     inPassage «rabbi-elazar-lod-dormasqit» = true ∧
     (words.drop 2).take 9 = ["יוסי", "פשוט", "ידיך", "וקבל", "עיניך", "פשט", "ידיו", "וקבל", "עיניו"]) ∧
    ((occurred st = true ∧ sightInPlace st = false) ↔ st = .caught) := by
  refine ⟨by decide, ?_⟩
  cases st <;> decide

theorem consequence (st : Stage) :
    (inPassage «rabbi-yose-b-dormasqit» = true ∧
     inPassage «rabbi-elazar-lod-dormasqit» = true ∧
     (words.drop 11).take 4 = ["בכה", "ר'", "אלעזר", "ואמר"] ∧
     (words.drop 18).take 5 = ["סוד", "ה'", "ליראיו", "ובריתו", "להודיעם"]) ∧
    (((context3bp11.drop 7).take 5 = ["שיחזרו", "עיני", "יוסי", "למקומן", "וחזרו"]) ∧ ((sightInPlace st = sightInPlace .initial ∧ occurred st ≠ occurred .initial) ↔ st = .restored)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases st <;> decide

end Talmud.YoseiAndTheWordsOfElazarInLod
