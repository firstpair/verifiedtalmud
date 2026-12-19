import VerifiedTalmud.Catalog
/-! 85b:19. Distinguish the quoted baraita about unripe olives from the preceding heading. Both classifications agree on refraining initially. The bracketed alternative in the continuation concerns an offering already brought. Following his attribution, treat Rabbi Ḥiyya’s discarding the liquid as the sap classification and Rabbi Shimon son of Rabbi Yehuda HaNasi’s dipping as recognition of oil. These uses identify readings in this dispute. -/
namespace Talmud.SapOrOilFromUnripeOlives
open Catalog

def words : List String := ["אין", "מביאין", "לא", "מבית", "הזבלים:", "והתניא", "אין", "מביאין", "אנפקטן"]

def context86ap2 : List String := ["אמר", "רב", "יוסף", "לא", "קשיא", "הא", "ר'", "חייא", "הא", "ר'", "שמעון", "בר", "רבי", "דר'", "חייא", "זריק", "ליה", "ור'", "שמעון", "בר", "רבי", "מטבל", "[ביה]", "(ליה)", "וסימניך", "עשירים", "מקמצין:"]
def context86ap1 : List String := ["ואם", "הביא", "פסול", "(והתניא", "ואם", "הביא", "כשר)", "מפני", "שהוא", "שרף"]
def accepted (after asOil : Bool) := after && asOil
def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((context86ap2.drop 0).take 3 = ["אמר", "רב", "יוסף"]) else
  if p = «rabbi-chiyya» then decide ((context86ap2.drop 13).take 4 = ["דר'", "חייא", "זריק", "ליה"]) else
  if p = «rabbi-shimon-b-rabbi» then decide ((context86ap2.drop 17).take 6 = ["ור'", "שמעון", "בר", "רבי", "מטבל", "[ביה]"]) else
  false

theorem textualCase (after : Bool) :
    ((words.drop 5).take 4 = ["והתניא", "אין", "מביאין", "אנפקטן"]) ∧
    (((context86ap1.drop 0).take 10 = ["ואם", "הביא", "פסול", "(והתניא", "ואם", "הביא", "כשר)", "מפני", "שהוא", "שרף"]) ∧ (accepted after false = accepted after true ↔ after = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases after <;> decide

theorem consequence (initiallyOver : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     inPassage «rabbi-shimon-b-rabbi» = true ∧
     (words.drop 6).take 3 = ["אין", "מביאין", "אנפקטן"]) ∧
    (((context86ap1.drop 0).take 10 = ["ואם", "הביא", "פסול", "(והתניא", "ואם", "הביא", "כשר)", "מפני", "שהוא", "שרף"]) ∧ ((accepted initiallyOver false = false ∧ accepted initiallyOver true = true) ↔ initiallyOver = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases initiallyOver <;> decide

end Talmud.SapOrOilFromUnripeOlives
