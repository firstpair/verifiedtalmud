import VerifiedTalmud.Catalog
/-! 3a:16–17. Count priests, Levites and Israelites once each. Use one scale of weight. The argument assumes that Torah study weighs no more than the Temple service, as stated in the baraita. -/
namespace Talmud.ServiceSetAsideForMegillah
open Catalog

def paragraph16 : List String := ["דאמר", "רב", "יהודה", "אמר", "רב", "כהנים", "בעבודתן", "ולוים", "בדוכנן", "וישראל", "במעמדן", "כולן", "מבטלין", "עבודתן", "ובאין", "לשמוע", "מקרא", "מגילה"]
def paragraph17 : List String := ["תניא", "נמי", "הכי", "כהנים", "בעבודתן", "ולוים", "בדוכנן", "וישראל", "במעמדן", "כולן", "מבטלין", "עבודתן", "ובאין", "לשמוע", "מקרא", "מגילה", "מכאן", "סמכו", "של", "בית", "רבי", "שמבטלין", "תלמוד", "תורה", "ובאין", "לשמוע", "מקרא", "מגילה", "קל", "וחומר", "מעבודה", "ומה", "עבודה", "שהיא", "חמורה", "מבטלינן", "תלמוד", "תורה", "לא", "כל", "שכן"]

def words : List String := paragraph16 ++ paragraph17


def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 2).take 1 = ["יהודה"]) else
  if p = «rav» then decide ((words.drop 3).take 2 = ["אמר", "רב"]) else
  false

theorem textualCase (k l i : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 5).take 6 = ["כהנים", "בעבודתן", "ולוים", "בדוכנן", "וישראל", "במעמדן"]) ∧
    (k = 1 → l = 1 → i = 1 → k + l + i = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (study service megillah : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 49).take 10 = ["ומה", "עבודה", "שהיא", "חמורה", "מבטלינן", "תלמוד", "תורה", "לא", "כל", "שכן"]) ∧
    (study ≤ service → service < megillah → study < megillah) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ServiceSetAsideForMegillah
