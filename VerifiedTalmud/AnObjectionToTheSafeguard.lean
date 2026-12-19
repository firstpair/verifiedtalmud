import VerifiedTalmud.Catalog
/-! 3b:9. On this reconstruction Hillel grants Shammai the argument against inferring an earlier onset yet proposes a safeguard. The extra policy can change the outcome precisely when independent evidence is absent. Hillel excludes a direct rule about the couple. Shammai’s concern is indirect avoidance. Treat that as a possible response rather than an inevitable consequence. -/
namespace Talmud.AnObjectionToTheSafeguard
open Catalog

def words : List String := ["ולמאן", "דתני", "האי", "לישנא", "הא", "תניא", "כי", "האיך", "לישנא", "משום", "בטול", "פריה", "ורביה"]

def context3bp10 : List String := ["הכי", "קאמר", "ליה", "הלל", "לשמאי", "אין", "טעמא", "קאמרת", "דאם", "איתא", "דהוה", "דם", "מעיקרא", "הוה", "אתי", "ומיהו", "עשה", "סייג", "לדבריך", "דמאי", "שנא", "מכל", "התורה", "כולה", "דעבדינן", "סייג"]
def context3bp11 : List String := ["אמר", "ליה", "א\"כ", "בטלת", "בנות", "ישראל", "מפריה", "ורביה", "והלל", "מפריה", "ורביה", "מי", "קאמינא", "לטהרות", "הוא", "דקאמינא"]
def context3bp12 : List String := ["ושמאי", "לטהרות", "נמי", "לא", "דאם", "כן", "לבו", "נוקפו", "ופורש"]
def retroactive (earlierEvidence precaution : Bool) := earlierEvidence || precaution
def avoided (direct indirect : Bool) := direct || indirect
def inPassage (p : Person) : Bool :=
  if p = «hillel» then decide ((context3bp10.drop 3).take 1 = ["הלל"]) else
  if p = «shammai» then decide ((context3bp10.drop 4).take 1 = ["לשמאי"]) else
  false

theorem textualCase (evidence : Bool) :
    (inPassage «hillel» = true ∧
     inPassage «shammai» = true ∧
     (words.drop 0).take 13 = ["ולמאן", "דתני", "האי", "לישנא", "הא", "תניא", "כי", "האיך", "לישנא", "משום", "בטול", "פריה", "ורביה"]) ∧
    (((context3bp10.drop 8).take 7 = ["דאם", "איתא", "דהוה", "דם", "מעיקרא", "הוה", "אתי"] ∧ (context3bp10.drop 15).take 4 = ["ומיהו", "עשה", "סייג", "לדבריך"]) ∧ (retroactive evidence true ≠ retroactive evidence false ↔ evidence = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases evidence <;> decide

theorem consequence (indirect : Bool) :
    (inPassage «hillel» = true ∧
     inPassage «shammai» = true ∧
     (words.drop 9).take 4 = ["משום", "בטול", "פריה", "ורביה"]) ∧
    (((context3bp11.drop 9).take 7 = ["מפריה", "ורביה", "מי", "קאמינא", "לטהרות", "הוא", "דקאמינא"] ∧ (context3bp12.drop 4).take 5 = ["דאם", "כן", "לבו", "נוקפו", "ופורש"]) ∧ (avoided false indirect ≠ avoided false false ↔ indirect = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases indirect <;> decide

end Talmud.AnObjectionToTheSafeguard
