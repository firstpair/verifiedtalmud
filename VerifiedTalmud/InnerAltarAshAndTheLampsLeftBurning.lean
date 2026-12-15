import VerifiedTalmud.Catalog
/-! 30b:9–10. The first flag says he has finished taking handfuls, the second that ash remains. He sweeps the remainder only at the end. The first flag says the lamps were found extinguished, the second that other lamps are burning. He cleans them and relights them from the burning ones; lamps still burning are left in place. -/
namespace Talmud.InnerAltarAshAndTheLampsLeftBurning
open Catalog

def paragraph9 : List String := ["מי", "שזכה", "בדישון", "מזבח", "הפנימי", "נכנס", "ונטל", "את", "הטני", "והניחו", "לפניו", "והיה", "חופן", "ונותן", "לתוכו", "ובאחרונה", "כיבד", "את", "השאר", "לתוכו", "והניחו", "ויצא"]
def paragraph10 : List String := ["מי", "שזכה", "בדישון", "המנורה", "נכנס", "ומצא", "ב'", "נרות", "מזרחית", "מערבית", "דולקין", "מדשן", "את", "השאר", "ומניח", "את", "אלו", "דולקין", "במקומן", "מצאן", "שכבו", "מדשנן", "ומדליקן", "מן", "הדולקין", "ואח\"כ", "מדשן", "את", "השאר"]

def words : List String := paragraph9 ++ paragraph10
abbrev sweepsNow (handfulsDone remainder : Bool) : Bool := handfulsDone && remainder
abbrev kindleFrom (extinguished othersBurning : Bool) : Bool := extinguished && othersBurning

theorem textualCase (r : Bool) :
    ((words.drop 15).take 5 = ["ובאחרונה", "כיבד", "את", "השאר", "לתוכו"]) ∧
    (sweepsNow false r = false ∧ sweepsNow true r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (b : Bool) :
    ((words.drop 41).take 6 = ["מצאן", "שכבו", "מדשנן", "ומדליקן", "מן", "הדולקין"]) ∧
    (kindleFrom true b = b ∧ kindleFrom false b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.InnerAltarAshAndTheLampsLeftBurning
