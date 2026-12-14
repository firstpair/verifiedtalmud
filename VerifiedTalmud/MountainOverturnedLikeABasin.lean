import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 2b:15. The flags mark that “beneath” is read literally and that Israel stood there. Read literally, standing beneath the mountain means it was held over them like a basin. The flags mark that Israel is under the mountain and that they accept the Torah. Acceptance is excellent; refusal under the mountain means burial there. -/
namespace Talmud.MountainOverturnedLikeABasin
open Catalog

def words : List String := ["דכתיב", "(שמות", "יט,", "יז)", "ויתיצבו", "בתחתית", "ההר", "ואמר", "רב", "דימי", "בר", "חמא", "מלמד", "שכפה", "הקב\"ה", "הר", "כגיגית", "על", "ישראל", "ואמר", "להם", "אם", "אתם", "מקבלין", "את", "התורה", "מוטב", "ואם", "לאו", "שם", "תהא", "קבורתכם"]

abbrev lifted (literalReading stoodThere : Bool) : Bool := literalReading && stoodThere
abbrev buried (underMountain accept : Bool) : Bool := underMountain && !accept

def inPassage (p : Person) : Bool :=
  if p = «rav-dimi-b-hama» then decide ((words.drop 9).take 3 = ["דימי", "בר", "חמא"]) else
  false

theorem textualCase (l s : Bool) :
    (inPassage «rav-dimi-b-hama» = true ∧
     (words.drop 4).take 3 = ["ויתיצבו", "בתחתית", "ההר"]) ∧
    (lifted l s = true ↔ l = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases s <;> decide

theorem consequence (u a : Bool) :
    (inPassage «rav-dimi-b-hama» = true ∧
     (words.drop 27).take 5 = ["ואם", "לאו", "שם", "תהא", "קבורתכם"]) ∧
    (buried u a = true ↔ u = true ∧ a = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> cases a <;> decide

end Talmud.MountainOverturnedLikeABasin
