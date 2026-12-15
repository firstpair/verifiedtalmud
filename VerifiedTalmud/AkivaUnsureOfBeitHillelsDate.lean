import VerifiedTalmud.Catalog
/-! 14b:5–6. The flags mark that he takes Beit Shammai’s stringency and Beit Hillel’s stringency. Taking both makes him the fool who walks in darkness. The flags mark that he was in doubt of his tradition and that he meant to follow Beit Hillel. Rabbi Akiva (written ר״ע) followed Beit Hillel but doubted their date. -/
namespace Talmud.AkivaUnsureOfBeitHillelsDate
open Catalog

def paragraph5 : List String := ["ומי", "עבדינן", "כתרי", "חומרי", "והתניא", "לעולם", "הלכה", "כדברי", "ב\"ה", "והרוצה", "לעשות", "כדברי", "ב\"ש", "עושה", "כדברי", "ב\"ה", "עושה", "מקולי", "ב\"ש", "ומקולי", "ב\"ה", "רשע", "מחומרי", "ב\"ש", "ומחומרי", "ב\"ה", "עליו", "הכתוב", "אומר", "(קהלת", "ב,", "יד)", "והכסיל", "בחשך", "הולך", "אלא", "אי", "כב\"ש", "בקוליהון", "ובחומריהון", "אי", "כב\"ה", "בקוליהון", "ובחומריהון"]
def paragraph6 : List String := ["ר\"ע", "גמריה", "אסתפק", "ליה", "ולא", "ידע", "אי", "ב\"ה", "באחד", "בשבט", "(אומר)", "אי", "בט\"ו", "בשבט", "(אומר)"]

def words : List String := paragraph5 ++ paragraph6
abbrev fool (shammaiStringency hillelStringency : Bool) : Bool := shammaiStringency && hillelStringency
abbrev twoTithes (doubt followsHillel : Bool) : Bool := doubt && followsHillel

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 44).take 1 = ["ר\"ע"]) else
  false

theorem textualCase (s h : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 32).take 3 = ["והכסיל", "בחשך", "הולך"]) ∧
    (fool s h = true ↔ s = true ∧ h = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases h <;> decide

theorem consequence (d h : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 45).take 3 = ["גמריה", "אסתפק", "ליה"]) ∧
    (twoTithes d h = true → d = true ∧ h = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases h <;> decide

end Talmud.AkivaUnsureOfBeitHillelsDate
