import VerifiedTalmud.Catalog

/-!
The list of lengths includes the closing paragraph of each chapter. Both
the paragraph and chapter numbers exposed by chapterAt start at one.
The interval theorem also excludes a hit beyond the last chapter, even
for lists containing zero lengths. Address assignments and translations
are editorial inputs. The words are checked separately against the reader.
-/
namespace Talmud.ChapterConcordance
open Catalog

def locate : List Nat → Nat → Option Nat
  | [], _ => none
  | w :: ws, p =>
    if p < w then some 0 else (locate ws (p - w)).map Nat.succ

theorem map_succ (o : Option Nat) (j : Nat) :
    o.map Nat.succ = some (j + 1) ↔ o = some j := by
  cases o <;> simp

theorem locate_iff (ws : List Nat) (p j : Nat) :
    locate ws p = some j ↔
    (ws.take j).sum ≤ p ∧ p < (ws.take (j + 1)).sum := by
  induction ws generalizing p j with
  | nil => simp [locate]
  | cons w ws ih =>
    cases j with
    | zero =>
      simp only [locate, List.take_zero, List.sum_nil, List.take_succ_cons, List.sum_cons]
      split
      · simp_all
      · cases locate ws (p - w) <;> simp_all
    | succ j =>
      simp only [locate, List.take_succ_cons, List.sum_cons]
      split
      · simp
        omega
      · rw [map_succ, ih]
        omega

def chapterAt (lengths : List Nat) : Nat → Option Nat
  | 0 => none
  | p + 1 => (locate lengths p).map Nat.succ

theorem bounds (lengths : List Nat) (j lo hi n : Nat)
    (lower : (lengths.take j).sum = lo)
    (upper : (lengths.take (j+1)).sum = hi) :
    chapterAt lengths n = some (j + 1) ↔ lo < n ∧ n ≤ hi := by
  cases n with
  | zero => simp [chapterAt]
  | succ p =>
    rw [chapterAt, map_succ, locate_iff, lower, upper]
    omega

/-- Remove the formula, optional word for chapter, completion clause and
    colon punctuation. Keep articles, abbreviations and spellings distinct. -/
def heading (closing : List String) : List String :=
  let after := (closing.drop 2).dropWhile (· == "פרק")
  (after.takeWhile (· != "וסליקא")).map fun s =>
    String.ofList (s.toList.filter (· != ':'))

/-- Name forms in the titles only. A school name does not identify a speaker. -/
def nameForm (person : Person) : List String :=
  if person = «rabbi-yishmael-b-elisha» then ["רבי", "ישמעאל"] else
  if person = «rabbi-eliezer-b-hyrcanus» then ["רבי", "אליעזר"] else
  if person = «rabbi-akiva» then ["רבי", "עקיבא"] else
  if person = «shammai» then ["שמאי"] else
  if person = «rabban-gamliel» then ["רבן", "גמליאל"] else []

end Talmud.ChapterConcordance
