import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 115b:4. The first quotation names Lotan and Shobal followed by Zibeon and Anah. The lists model just the cited words. Anah alone occurs in both quoted lists. The exposition takes him to be Zibeon’s son despite appearing alongside him in the first list. -/
namespace Talmud.SeirAndTheTwoGenerationsOfAnah
open Catalog

def words : List String := ["קרא", "עליו", "את", "המקרא", "הזה", "(בראשית", "לו,", "כ)", "אלה", "בני", "שעיר", "החורי", "יושבי", "הארץ", "לוטן", "ושובל", "וצבעון", "וענה", "וכתיב", "(בראשית", "לו,", "כד)", "אלה", "בני", "צבעון", "ואיה", "וענה", "אלא", "מלמד", "שבא", "צבעון", "על", "אמו", "והוליד", "ענה"]

abbrev cited (father : Person) : List Person := if father = «seir» then [«lotan-son-of-seir»,«shobal-son-of-seir»,«zibeon-son-of-seir»,«anah-son-of-zibeon»] else if father = «zibeon-son-of-seir» then [«aiah-son-of-zibeon»,«anah-son-of-zibeon»] else []

def inPassage (p : Person) : Bool :=
  if p = «seir» then decide ((words.drop 10).take 1 = ["שעיר"]) else
  if p = «lotan-son-of-seir» then decide ((words.drop 14).take 1 = ["לוטן"]) else
  if p = «shobal-son-of-seir» then decide ((words.drop 15).take 1 = ["ושובל"]) else
  if p = «zibeon-son-of-seir» then decide ((words.drop 16).take 1 = ["וצבעון"]) else
  if p = «anah-son-of-zibeon» then decide ((words.drop 17).take 1 = ["וענה"]) else
  if p = «aiah-son-of-zibeon» then decide ((words.drop 25).take 1 = ["ואיה"]) else
  false

theorem textualCase  :
    (inPassage «seir» = true ∧
     inPassage «lotan-son-of-seir» = true ∧
     inPassage «shobal-son-of-seir» = true ∧
     inPassage «zibeon-son-of-seir» = true ∧
     inPassage «anah-son-of-zibeon» = true ∧
     inPassage «aiah-son-of-zibeon» = true ∧
     (words.drop 8).take 4 = ["אלה", "בני", "שעיר", "החורי"] ∧
     (words.drop 14).take 4 = ["לוטן", "ושובל", "וצבעון", "וענה"]) ∧
    ((cited «seir»).drop 2 = [«zibeon-son-of-seir»,«anah-son-of-zibeon»]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «seir» = true ∧
     inPassage «lotan-son-of-seir» = true ∧
     inPassage «shobal-son-of-seir» = true ∧
     inPassage «zibeon-son-of-seir» = true ∧
     inPassage «anah-son-of-zibeon» = true ∧
     inPassage «aiah-son-of-zibeon» = true ∧
     (words.drop 22).take 5 = ["אלה", "בני", "צבעון", "ואיה", "וענה"] ∧
     (words.drop 33).take 2 = ["והוליד", "ענה"]) ∧
    ((cited «seir»).filter (fun n => (cited «zibeon-son-of-seir»).contains n) = [«anah-son-of-zibeon»] ∧ cited «zibeon-son-of-seir» = [«aiah-son-of-zibeon»,«anah-son-of-zibeon»]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SeirAndTheTwoGenerationsOfAnah
