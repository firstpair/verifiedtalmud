import VerifiedTalmud.Catalog
/-! 67b:10–12. The first flag marks disqualifying a priest’s daughter from teruma, the second enabling her to eat it. These five disqualify but do not enable her to eat. The first flag marks doubt about which died first, the second ḥalitza. When the house fell on him and his brother’s daughter and it is unknown who died first, her rival performs ḥalitza and not levirate marriage. -/
namespace Talmud.DisqualifyButDoNotFeed
open Catalog

def paragraph10 : List String := ["מתני׳", "העובר", "והיבם", "והאירוסין", "והחרש", "ובן", "תשע", "שנים", "ויום", "אחד", "פוסלין", "ולא", "מאכילין"]
def paragraph11 : List String := ["ספק", "שהוא", "בן", "ט'", "שנים", "ויום", "אחד", "ספק", "שאינו", "ספק", "הביא", "ב'", "שערות", "וספק", "שלא", "הביא"]
def paragraph12 : List String := ["נפל", "הבית", "עליו", "ועל", "בת", "אחיו", "ואין", "ידוע", "אי", "זה", "מת", "ראשון", "צרתה", "חולצת", "ולא", "מתייבמת:"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev outcome (disqualifies enables : Bool) : Bool := disqualifies && !enables
abbrev rivalRite (doubtful halitza : Bool) : Bool := halitza || !doubtful

theorem textualCase (e : Bool) :
    ((words.drop 1).take 12 = ["העובר", "והיבם", "והאירוסין", "והחרש", "ובן", "תשע", "שנים", "ויום", "אחד", "פוסלין", "ולא", "מאכילין"]) ∧
    (outcome true e = !e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (d : Bool) :
    ((words.drop 41).take 3 = ["צרתה", "חולצת", "ולא"]) ∧
    (rivalRite d true = true ∧ rivalRite true false = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.DisqualifyButDoNotFeed
