import VerifiedTalmud.Catalog
/-! 10a:9–12. Number the zones zero for where people stand clothed, one for the mixed room and two for where they stand naked. The two kinds are greetings and sacred recitation. The flag marks a bathhouse with people in it. His statement applies the rule even when no one is there. -/
namespace Talmud.BathhouseThreeZones
open Catalog

def paragraph9 : List String := ["אמר", "רב", "אדא", "בר", "אהבה", "מתפלל", "אדם", "תפלתו", "בבית", "המרחץ", "מיתיבי", "הנכנס", "לבית", "המרחץ", "מקום", "שב\"א", "עומדין", "לבושין", "יש", "שם", "מקרא", "ותפלה", "ואין", "צריך", "לומר", "שאילת", "שלום", "ומניח", "תפילין", "ואין", "צריך", "לומר", "שאינו", "חולץ"]
def paragraph10 : List String := ["מקום", "שבני", "אדם", "עומדים", "ערומים", "ולבושין", "יש", "שם", "שאילת", "שלום", "ואין", "שם", "מקרא", "ותפלה", "ואינו", "חולץ", "תפילין", "ואינו", "מניח", "לכתחלה"]
def paragraph11 : List String := ["מקום", "שבני", "אדם", "עומדין", "ערומים", "אין", "שם", "שאילת", "שלום", "ואין", "צריך", "לומר", "מקרא", "ותפלה", "וחולץ", "תפילין", "ואין", "צריך", "לומר", "שאינו", "מניחן"]
def paragraph12 : List String := ["כי", "קאמר", "רב", "אדא", "בר", "אהבה", "במרחץ", "שאין", "בו", "אדם", "והא", "אמר", "רבי", "יוסי", "בר", "חנינא", "מרחץ", "שאמרו", "אע\"פ", "שאין", "בו", "אדם", "בית", "הכסא", "שאמרו", "אע\"פ", "שאין", "בו", "צואה"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12
abbrev allowed (zone : Nat) : Nat := 2 - zone
abbrev restricted (_occupied : Bool) := true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 88).take 3 = ["יוסי", "בר", "חנינא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 18).take 4 = ["יש", "שם", "מקרא", "ותפלה"] ∧
     (words.drop 40).take 8 = ["יש", "שם", "שאילת", "שלום", "ואין", "שם", "מקרא", "ותפלה"] ∧
     (words.drop 59).take 4 = ["אין", "שם", "שאילת", "שלום"]) ∧
    (allowed 0 = 2 ∧ allowed 1 = 1 ∧ allowed 2 = 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (o : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 81).take 4 = ["במרחץ", "שאין", "בו", "אדם"] ∧
     (words.drop 97).take 3 = ["בית", "הכסא", "שאמרו"]) ∧
    (restricted o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.BathhouseThreeZones
