import VerifiedTalmud.Catalog
/-! 3:7:7. The preceding exchange identifies the brother as Abime. Keep the assessing Yose distinct from any assumed patronymic. The earlier sequence expands the set of loaves and the later one contracts it. Treat the assessment as a preference. -/
namespace Talmud.HefaAndAbimeOnSuccessiveOaths
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "יוֹסֵי.", "מִסְתַּבְּרָא", "כְאַחוֹי", "דְחֵיפָה", "בָּאַחֲרִיָיתָא", "וּכְחֵיפָה", "בְקַדְמִיתָא."]

abbrev favorsBrother (later : Bool) := later
abbrev prefers (later brother : Bool) := favorsBrother later == brother

def inPassage (p : Person) : Bool :=
  if p = «abime-the-brother-of-hefa» then decide ((words.drop 4).take 2 = ["כְאַחוֹי", "דְחֵיפָה"]) else
  if p = «hefa-brother-of-abime» then decide ((words.drop 7).take 1 = ["וּכְחֵיפָה"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «abime-the-brother-of-hefa» = true ∧
     inPassage «hefa-brother-of-abime» = true ∧
     (words.drop 0).take 7 = ["אָמַר", "רִבִּי", "יוֹסֵי.", "מִסְתַּבְּרָא", "כְאַחוֹי", "דְחֵיפָה", "בָּאַחֲרִיָיתָא"]) ∧
    (prefers true b = true ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «abime-the-brother-of-hefa» = true ∧
     inPassage «hefa-brother-of-abime» = true ∧
     (words.drop 7).take 2 = ["וּכְחֵיפָה", "בְקַדְמִיתָא."]) ∧
    (prefers false b = true ↔ prefers true b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.HefaAndAbimeOnSuccessiveOaths
