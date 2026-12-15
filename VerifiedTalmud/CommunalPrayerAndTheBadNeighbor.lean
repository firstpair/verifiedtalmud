import VerifiedTalmud.Catalog
/-! 8a:4–5. Track the conjunction praised in the baraita, without inferring that no other deeds have merit. Record Jeremiah as the citation and vary the presence of a local synagogue. -/
namespace Talmud.CommunalPrayerAndTheBadNeighbor
open Catalog

def paragraph4 : List String := ["תניא", "נמי", "הכי", "רבי", "נתן", "אומר", "מנין", "שאין", "הקב\"ה", "מואס", "בתפלתן", "של", "רבים", "שנאמר", "הן", "אל", "כביר", "ולא", "ימאס", "וכתיב", "פדה", "בשלום", "נפשי", "מקרב", "לי", "וגו'", "אמר", "הקב\"ה", "כל", "העוסק", "בתורה", "ובגמילות", "חסדים", "ומתפלל", "עם", "הצבור", "מעלה", "אני", "עליו", "כאילו", "פדאני", "לי", "ולבני", "מבין", "אומות", "העולם"]
def paragraph5 : List String := ["אמר", "ר\"ל", "כל", "מי", "שיש", "לו", "בית", "הכנסת", "בעירו", "ואינו", "נכנס", "שם", "להתפלל", "נקרא", "שכן", "רע", "שנאמר", "(ירמיהו", "יב,", "יד)", "כה", "אמר", "ה'", "על", "כל", "שכני", "הרעים", "הנוגעים", "בנחלה", "אשר", "הנחלתי", "את", "עמי", "את", "ישראל", "ולא", "עוד", "אלא", "שגורם", "גלות", "לו", "ולבניו", "שנא'", "(ירמיהו", "יב,", "יד)", "הנני", "נותשם", "מעל", "אדמתם", "ואת", "בית", "יהודה", "אתוש", "מתוכם."]

def words : List String := paragraph4 ++ paragraph5
abbrev merit (study kindness publicPrayer : Bool) := study && kindness && publicPrayer
abbrev reproach (nearby enters : Bool) := nearby && !enters
abbrev speakers := («rabbi-natan-habavli»,«rabbi-shimon-b-lakish»,«jeremiah»)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-natan-habavli» then decide ((words.drop 3).take 2 = ["רבי", "נתן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 47).take 1 = ["ר\"ל"]) else
  if p = «jeremiah» then decide ((words.drop 63).take 1 = ["(ירמיהו"]) else
  false

theorem textualCase (s k : Bool) :
    (inPassage «rabbi-natan-habavli» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «jeremiah» = true ∧
     (words.drop 3).take 3 = ["רבי", "נתן", "אומר"] ∧
     (words.drop 28).take 8 = ["כל", "העוסק", "בתורה", "ובגמילות", "חסדים", "ומתפלל", "עם", "הצבור"]) ∧
    (speakers.1 = «rabbi-natan-habavli» ∧ (merit s k true = true ↔ s = true ∧ k = true)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases k <;> decide

theorem consequence (l : Bool) :
    (inPassage «rabbi-natan-habavli» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «jeremiah» = true ∧
     (words.drop 46).take 16 = ["אמר", "ר\"ל", "כל", "מי", "שיש", "לו", "בית", "הכנסת", "בעירו", "ואינו", "נכנס", "שם", "להתפלל", "נקרא", "שכן", "רע"] ∧
     (words.drop 63).take 3 = ["(ירמיהו", "יב,", "יד)"]) ∧
    (speakers.2 = («rabbi-shimon-b-lakish»,«jeremiah») ∧ (reproach l false ≠ reproach l true ↔ l = true)) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.CommunalPrayerAndTheBadNeighbor
