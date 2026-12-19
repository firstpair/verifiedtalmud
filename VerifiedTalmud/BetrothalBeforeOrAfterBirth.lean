import VerifiedTalmud.Catalog
/-! 19a:20. The baraita is introduced as supporting Rav Pappa against Rabbi Oshaya. The first husband dies before the new brother is born, the second after both events. Compare 19a:19. The first widow remains exempt. Only the second loses the levirate marriage option, retaining ḥalitza. -/
namespace Talmud.BetrothalBeforeOrAfterBirth
open Catalog

def words : List String := ["עשה", "בה", "מאמר", "ואח\"כ", "נולד", "אח", "או", "שנולד", "לו", "אח", "ואח\"כ", "עשה", "בה", "מאמר", "ומת", "הראשונה", "יוצאה", "משום", "אשת", "אחיו", "שלא", "היה", "בעולמו", "ושניה", "חולצת", "ולא", "מתייבמת"]

def context19ap19 : List String := ["תניא", "כוותיה", "דרב", "פפא", "ותיובתא", "דר'", "אושעיא", "שני", "אחים", "בעולם", "אחד", "ומת", "אחד", "מהם", "בלא", "ולד", "ועמד", "השני", "הזה", "לעשות", "מאמר", "ביבמתו", "ולא", "הספיק", "לעשות", "בה", "מאמר", "עד", "שנולד", "לו", "אח", "ומת", "הראשונה", "יוצאה", "משום", "אשת", "אחיו", "שלא", "היה", "בעולמו", "ושניה", "או", "חולצת", "או", "מתייבמת"]
inductive Timing where
  | absent | beforeBirth | afterBirth
  deriving DecidableEq
inductive Disposition where
  | exempt | either | releaseOnly
  deriving DecidableEq
def course (first : Bool) (t : Timing) : Disposition :=
  if first then .exempt else if t = .absent then .either else .releaseOnly
def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((context19ap19.drop 2).take 2 = ["דרב", "פפא"]) else
  if p = «rabbi-oshaya» then decide ((context19ap19.drop 5).take 2 = ["דר'", "אושעיא"]) else
  false

theorem textualCase (first : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 0).take 15 = ["עשה", "בה", "מאמר", "ואח\"כ", "נולד", "אח", "או", "שנולד", "לו", "אח", "ואח\"כ", "עשה", "בה", "מאמר", "ומת"]) ∧
    (((context19ap19.drop 40).take 5 = ["ושניה", "או", "חולצת", "או", "מתייבמת"]) ∧ (course first .beforeBirth = course first .afterBirth)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases first <;> decide

theorem consequence (first : Bool) (t : Timing) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 15).take 12 = ["הראשונה", "יוצאה", "משום", "אשת", "אחיו", "שלא", "היה", "בעולמו", "ושניה", "חולצת", "ולא", "מתייבמת"]) ∧
    (((context19ap19.drop 40).take 5 = ["ושניה", "או", "חולצת", "או", "מתייבמת"]) ∧ (course first t = .releaseOnly ↔ first = false ∧ t ≠ .absent)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases first <;> cases t <;> decide

end Talmud.BetrothalBeforeOrAfterBirth
