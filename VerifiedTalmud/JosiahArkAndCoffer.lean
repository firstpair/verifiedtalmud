import VerifiedTalmud.Catalog
/-! 5b:17. The coffer sent by the Philistines accompanied the Ark in concealment. The model restricts the inventory to these two objects. The baraita names Josiah. The model assigns items concealed with the Ark to the same act. -/
namespace Talmud.JosiahArkAndCoffer
open Catalog

def words : List String := ["וארגז", "ששגרו", "פלשתים", "דורון", "לאלהי", "ישראל", "שנאמר", "(שמואל", "א", "ו,", "ח)", "ואת", "כלי", "הזהב", "אשר", "השיבותם", "לו", "אשם", "תשימו", "בארגז", "מצדו", "ומי", "גנזו", "יאשיה", "מלך", "יהודה", "גנזו", "שנאמר", "(דברי", "הימים", "ב", "לה,", "ג)", "ויאמר", "המלך", "אל", "הכהנים", "תנו", "את", "ארון", "הקדש"]

inductive Object where
  | ark
  | coffer
def secludedWithArk : Object → Bool
  | .ark => true
  | .coffer => true
def credited (p : Person) (item : Object) := decide (p = «josiah») && secludedWithArk item

def inPassage (p : Person) : Bool :=
  if p = «josiah» then decide ((words.drop 23).take 3 = ["יאשיה", "מלך", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «josiah» = true ∧
     (words.drop 0).take 6 = ["וארגז", "ששגרו", "פלשתים", "דורון", "לאלהי", "ישראל"]) ∧
    (credited «josiah» .coffer = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Person) (item : Object) :
    (inPassage «josiah» = true ∧
     (words.drop 21).take 6 = ["ומי", "גנזו", "יאשיה", "מלך", "יהודה", "גנזו"]) ∧
    (credited p item = true ↔ p = «josiah») := by
  refine ⟨by decide, ?_⟩
  cases item <;> simp [credited, secludedWithArk]

end Talmud.JosiahArkAndCoffer
