import VerifiedTalmud.Catalog
/-! 75a:19. Rabbi Shmuel bar Naḥmani in the name of Rabbi Yonatan (the Amora); flags: manna fell, precious stones fell with it. The donors brought what had fallen in the morning, the stones with the manna; the princes brought their onyx stones from it. -/
namespace Talmud.PreciousStonesWithTheManna
open Catalog

def words : List String := ["(שמות", "לו,", "ג)", "והם", "הביאו", "אליו", "עוד", "נדבה", "בבקר", "בבקר", "מאי", "בבקר", "בבקר", "א\"ר", "שמואל", "בר", "נחמני", "א\"ר", "יונתן", "מדבר", "שירד", "להם", "בבקר", "בבקר", "מלמד", "שירדו", "להם", "לישראל", "אבנים", "טובות", "ומרגליות", "עם", "המן", "(שמות", "לה,", "כז)", "והנשיאים", "הביאו", "את", "אבני", "השהם", "תנא", "נשיאים", "ממש", "וכן", "הוא", "אומר", "(משלי", "כה,", "יד)", "נשיאים", "ורוח", "וגשם", "אין"]

abbrev morningFall (manna stones : Bool) : Bool := manna && stones

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shmuel-b-nahmani» then decide ((words.drop 14).take 3 = ["שמואל", "בר", "נחמני"]) else
  if p = «rabbi-yonatan» then decide ((words.drop 18).take 1 = ["יונתן"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     (words.drop 24).take 7 = ["מלמד", "שירדו", "להם", "לישראל", "אבנים", "טובות", "ומרגליות"]) ∧
    (morningFall true a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     (words.drop 10).take 3 = ["מאי", "בבקר", "בבקר"]) ∧
    (morningFall true true = true ∧ morningFall false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PreciousStonesWithTheManna
