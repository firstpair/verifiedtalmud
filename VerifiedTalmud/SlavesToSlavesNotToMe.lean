import VerifiedTalmud.Catalog
/-! 22b:4–5. The ear heard at Sinai “for to Me the children of Israel are slaves”, not slaves to slaves; this man acquired a master, so his ear is pierced. The flags mark hearing at Sinai and acquiring a master. They were witnesses in Egypt when God passed over the lintel and the two doorposts. Counting the lintel once and the doorposts twice, three parts of the doorway were witnesses. -/
namespace Talmud.SlavesToSlavesNotToMe
open Catalog

def paragraph4 : List String := ["רבן", "יוחנן", "בן", "זכאי", "היה", "דורש", "את", "המקרא", "הזה", "כמין", "חומר", "מה", "נשתנה", "אזן", "מכל", "אברים", "שבגוף", "אמר", "הקב\"ה", "אזן", "ששמעה", "קולי", "על", "הר", "סיני", "בשעה", "שאמרתי", "(ויקרא", "כה,", "נה)", "כי", "לי", "בני", "ישראל", "עבדים", "ולא", "עבדים", "לעבדים", "והלך", "זה", "וקנה", "אדון", "לעצמו", "ירצע"]
def paragraph5 : List String := ["ור\"ש", "ב\"ר", "היה", "דורש", "את", "המקרא", "הזה", "כמין", "חומר", "מה", "נשתנה", "דלת", "ומזוזה", "מכל", "כלים", "שבבית", "אמר", "הקב\"ה", "דלת", "ומזוזה", "שהיו", "עדים", "במצרים", "בשעה", "שפסחתי", "על", "המשקוף", "ועל", "שתי", "המזוזות", "ואמרתי", "כי", "לי", "בני", "ישראל", "עבדים", "ולא", "עבדים", "לעבדים", "והוצאתים", "מעבדות", "לחירות", "והלך", "זה", "וקנה", "אדון", "לעצמו", "ירצע", "בפניהם:"]

def words : List String := paragraph4 ++ paragraph5
abbrev pierced (heardAtSinai acquiredMaster : Bool) : Bool := heardAtSinai && acquiredMaster
abbrev markedParts (lintel posts : Nat) : Nat := lintel + posts

def inPassage (p : Person) : Bool :=
  if p = «rabban-yochanan-b-zakkai» then decide ((words.drop 0).take 4 = ["רבן", "יוחנן", "בן", "זכאי"]) else
  if p = «rabbi-shimon-b-rabbi» then decide ((words.drop 44).take 2 = ["ור\"ש", "ב\"ר"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabban-yochanan-b-zakkai» = true ∧
     inPassage «rabbi-shimon-b-rabbi» = true ∧
     (words.drop 38).take 6 = ["והלך", "זה", "וקנה", "אדון", "לעצמו", "ירצע"]) ∧
    (pierced true m = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (l p : Nat) :
    (inPassage «rabban-yochanan-b-zakkai» = true ∧
     inPassage «rabbi-shimon-b-rabbi» = true ∧
     (words.drop 68).take 6 = ["שפסחתי", "על", "המשקוף", "ועל", "שתי", "המזוזות"]) ∧
    (l = 1 → p = 2 → markedParts l p = 3) := by
  refine ⟨by decide, ?_⟩
  unfold markedParts
  omega

end Talmud.SlavesToSlavesNotToMe
