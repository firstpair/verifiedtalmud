import VerifiedTalmud.Catalog
/-! SOURCE: eighteen reviewed name occurrences in fifteen Jerusalem
Talmud paragraphs. The sample was selected for suspected translation
differences and includes three nearby controls. It is not a random sample.
The reader audit verifies all three words against each cited paragraph,
including punctuation and the spelling of the diacritics. Zero-based word
offsets are ordered pointed Hebrew, Venice, original English. Occurrence
counts only the two names in question, starting at one.
MODEL: unqualified names are index labels, not biographical identifications.
The comparison does not adjudicate variant readings. -/
namespace Talmud.NameWitnesses
open Catalog

structure Row where
  ref : String
  occurrence : Nat
  offsets : List Nat
  pointed : String
  venice : String
  original : String
  deriving DecidableEq

def sample : List Row := [
  ⟨"Jerusalem Talmud Ketubot 10:3:2", 1, [70, 71, 109], "יוֹחָנָן.", "יוחנן", "Joḥanan:"⟩,
  ⟨"Jerusalem Talmud Ketubot 10:3:2", 2, [82, 83, 125], "יוֹנָתָן.", "יונתן", "Joḥanan:"⟩,
  ⟨"Jerusalem Talmud Bava Batra 4:8:4", 1, [38, 38, 57], "יוֹנָתָן.", "יונתן", "Joḥanan:"⟩,
  ⟨"Jerusalem Talmud Bikkurim 3:6:3", 1, [21, 22, 37], "יוֹנָתָן.", "יונתן", "Joḥanan:"⟩,
  ⟨"Jerusalem Talmud Chagigah 3:7:3", 1, [6, 6, 9], "יוֹנָתָן.", "יונתן", "Joḥanan:"⟩,
  ⟨"Jerusalem Talmud Gittin 5:6:6", 1, [52, 50, 87], "יוֹנָתָן.", "יונתן", "Joḥanan:"⟩,
  ⟨"Jerusalem Talmud Ketubot 5:7:3", 1, [20, 20, 27], "יוֹנָתָן.", "יונתן", "Joḥanan:"⟩,
  ⟨"Jerusalem Talmud Sheviit 1:1:5", 1, [4, 4, 7], "יוֹנָתָן", "יונתן", "Joḥanan:"⟩,
  ⟨"Jerusalem Talmud Sotah 9:13:6", 1, [23, 22, 30], "יוֹנָתָן", "יונתן", "Joḥanan"⟩,
  ⟨"Jerusalem Talmud Eruvin 8:3:4", 1, [4, 4, 7], "יוֹחָנָן", "יוחנן", "Joḥanan"⟩,
  ⟨"Jerusalem Talmud Eruvin 8:3:4", 2, [24, 24, 42], "יוֹנָתָן.", "יונתן", "Joḥanan,"⟩,
  ⟨"Jerusalem Talmud Berakhot 2:5:4", 1, [47, 44, 57], "יוֹנָתָן", "יונתן", "Joḥanan"⟩,
  ⟨"Jerusalem Talmud Shabbat 4:2:9", 1, [6, 6, 9], "יוֹנָתָן.", "יונתן", "Joḥanan:"⟩,
  ⟨"Jerusalem Talmud Sotah 1:8:8", 1, [2, 2, 1], "יוֹנָתָן", "יונתן", "Joḥanan"⟩,
  ⟨"Jerusalem Talmud Shabbat 14:4:9", 1, [6, 6, 9], "יוֹנָתָן.", "יונתן", "Joḥanan:"⟩,
  ⟨"Jerusalem Talmud Megillah 1:4:12", 1, [13, 13, 12], "יוֹחָנָן", "יוחנן", "Jonathan"⟩,
  ⟨"Jerusalem Talmud Maaser Sheni 1:1:19", 1, [8, 8, 17], "יוֹחָנָן", "יונתן", "Joḥanan:"⟩,
  ⟨"Jerusalem Talmud Maaser Sheni 1:1:19", 2, [14, 14, 30], "יוֹנָתָן", "יונתן", "Joḥanan:"⟩]

def decode : String → Option Person
  | "יוֹנָתָן" | "יוֹנָתָן." | "יונתן" | "Jonathan" => some «rabbi-yonatan»
  | "יוֹחָנָן" | "יוֹחָנָן." | "יוחנן" | "Joḥanan" | "Joḥanan:" | "Joḥanan,"
  | "Joḥanan" | "Joḥanan:" => some «rabbi-yochanan-b-napacha»
  | _ => none

def position (r : Row) := (r.ref,r.occurrence)
def pairs (a b : Row → String) :=
  sample.map fun r => (decode (a r),decode (b r))

def selected (a b : Row → String) (p q : Person) :=
  (pairs a b).count (some p,some q)

def differences (a b : Row → String) :=
  (sample.filter fun r => decode (a r) != decode (b r)).map position

open Row
set_option maxRecDepth 8192 in
set_option maxHeartbeats 900000 in
theorem distinct : (sample.map position).Nodup ∧ sample.length=18 ∧
    (sample.map ref).eraseDups.length=15 := by decide

theorem parsed : sample.all (fun r =>
    (decode r.pointed).isSome && (decode r.venice).isSome &&
    (decode r.original).isSome)=true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 900000 in
theorem veniceVariant : differences pointed venice =
    [("Jerusalem Talmud Maaser Sheni 1:1:19",1)] ∧
    selected pointed venice «rabbi-yochanan-b-napacha» «rabbi-yonatan»=1 ∧ selected pointed venice «rabbi-yonatan» «rabbi-yochanan-b-napacha»=0 := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 900000 in
theorem bothDirections : selected pointed original «rabbi-yonatan» «rabbi-yochanan-b-napacha»=14 ∧
    selected pointed original «rabbi-yochanan-b-napacha» «rabbi-yonatan»=1 ∧ selected pointed original «rabbi-yochanan-b-napacha» «rabbi-yochanan-b-napacha»=3 := by decide

theorem firstControl :
    (sample.take 2).map (fun r => decode r.pointed) = [some «rabbi-yochanan-b-napacha»,some «rabbi-yonatan»] ∧
    (sample.take 2).map original=["Joḥanan:","Joḥanan:"] := by decide

def correct (f : Row → Option Person) := ∀ r ∈ sample, f r=decode r.pointed

theorem notByParagraph (f : String → String → Option Person) :
    ¬correct (fun r => f r.ref r.original) := by
  intro h
  have a := h sample[0] (List.getElem_mem _)
  have b := h sample[1] (List.getElem_mem _)
  change f "Jerusalem Talmud Ketubot 10:3:2" "Joḥanan:"=some «rabbi-yochanan-b-napacha» at a
  change f "Jerusalem Talmud Ketubot 10:3:2" "Joḥanan:"=some «rabbi-yonatan» at b
  exact absurd (Option.some.inj (a.symm.trans b)) (by decide)

theorem cannotSwap (f : Option Person → Option Person)
    (h : f (some «rabbi-yochanan-b-napacha»)=some «rabbi-yonatan») :
    ¬correct (fun r => f (decode r.original)) := by
  intro ok
  have a := ok sample[0] (List.getElem_mem _)
  change f (some «rabbi-yochanan-b-napacha»)=some «rabbi-yochanan-b-napacha» at a
  exact absurd (Option.some.inj (a.symm.trans h)) (by decide)

end Talmud.NameWitnesses
